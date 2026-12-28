"""Reelpack: paste a link, get a .zip of every video on that page."""
import hashlib
import html
import ipaddress
import json
import os
import re
import shutil
import socket
import subprocess
import threading
import time
import uuid
import zipfile
from concurrent.futures import ThreadPoolExecutor
from urllib.parse import parse_qs, quote, urljoin, urlparse, unquote

import httpx
from fastapi import FastAPI, HTTPException
from fastapi.responses import FileResponse, JSONResponse
from fastapi.staticfiles import StaticFiles
from pydantic import BaseModel

try:
    import yt_dlp  # used only with an allow-list of extractors
except Exception:  # pragma: no cover
    yt_dlp = None

WORK = os.environ.get("REELPACK_WORK", "/tmp/reelpack")
MAX_VIDEOS = int(os.environ.get("MAX_VIDEOS", "20"))
MAX_TOTAL = int(os.environ.get("MAX_TOTAL_MB", "1500")) * 1024 * 1024
MAX_FILE = int(os.environ.get("MAX_FILE_MB", "1000")) * 1024 * 1024
JOB_TTL = 30 * 60          # files kept 30 min after a job ends
JOB_TIMEOUT = 15 * 60      # a job may run 15 min at most
UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/131.0 Safari/537.36")
# Wikimedia asks tools to say who they are, and slows down ones that look like a browser.
WIKI_UA = "Reelpack/1.1 (https://reelpack-production-4896c3f2.up.railway.app; https://github.com/joseph-hawkins-ai/reelpack)"
VIDEO_EXT = (".mp4", ".webm", ".mov", ".m4v", ".mkv", ".ogv", ".ogg", ".avi", ".3gp", ".mpg", ".mpeg", ".ts")
HLS_EXT = (".m3u8",)

# Sites whose terms forbid downloading (or forbid tools like this one): refused outright.
# domain -> the name a visitor knows it by
BLOCKED = {
    "youtube.com": "YouTube", "youtu.be": "YouTube", "youtube-nocookie.com": "YouTube",
    "googlevideo.com": "YouTube", "tiktok.com": "TikTok", "tiktokv.com": "TikTok", "tiktokcdn.com": "TikTok",
    "instagram.com": "Instagram", "cdninstagram.com": "Instagram",
    "facebook.com": "Facebook", "fb.watch": "Facebook", "fb.com": "Facebook", "fbcdn.net": "Facebook",
    "twitter.com": "X (Twitter)", "x.com": "X (Twitter)", "twimg.com": "X (Twitter)",
    "netflix.com": "Netflix", "hulu.com": "Hulu", "disneyplus.com": "Disney+",
    "primevideo.com": "Prime Video", "amazon.com": "Amazon", "max.com": "Max", "hbomax.com": "Max",
    "twitch.tv": "Twitch", "snapchat.com": "Snapchat", "linkedin.com": "LinkedIn",
    "pinterest.com": "Pinterest", "pin.it": "Pinterest", "reddit.com": "Reddit", "redd.it": "Reddit",
    "threads.net": "Threads", "threads.com": "Threads", "spotify.com": "Spotify",
    "dailymotion.com": "Dailymotion", "dai.ly": "Dailymotion", "bilibili.com": "Bilibili",
    "kick.com": "Kick", "rumble.com": "Rumble", "patreon.com": "Patreon", "onlyfans.com": "OnlyFans",
    "apple.com": "Apple", "paramountplus.com": "Paramount+", "peacocktv.com": "Peacock",
    "vimeo.com": "Vimeo", "vimeocdn.com": "Vimeo", "ted.com": "TED", "tedcdn.com": "TED",
    "coverr.co": "Coverr",
}
# Ads for a paid stock library, shown on free-clip sites: not the page's own videos.
AD_VIDEO = re.compile(r"^https?://[^/]*picdn\.net/shutterstock/|^https?://[^/]*shutterstock\.com/", re.I)
YTDLP_GENERIC = ["Generic"]

app = FastAPI(title="Reelpack")
JOBS = {}
LOCK = threading.Lock()
POOL = ThreadPoolExecutor(max_workers=2)


class Silent:
    """yt-dlp prints the whole link when it fails; the log should only ever hold the site's name."""
    def debug(self, msg):
        pass
    info = warning = error = debug


class Friendly(Exception):
    """An error in words for the visitor: a heading, a sentence, and a code for the log."""
    def __init__(self, msg, title=None, code="error"):
        super().__init__(msg)
        self.title, self.code = title, code


def log(host, outcome):
    """One line per job: the site's host and how it ended. Never the full link."""
    print(f"job host={host or '-'} outcome={outcome}", flush=True)


# ---------------------------------------------------------------- safety
def host_of(url):
    return (urlparse(url).hostname or "").lower().rstrip(".")


def host_match(host, domains):
    return any(host == d or host.endswith("." + d) for d in domains)


def check_public(url):
    p = urlparse(url)
    if p.scheme not in ("http", "https") or not p.hostname:
        raise Friendly("Copy the link again from your browser's address bar or the Share button, then paste it here.",
                       "That doesn't look like a link", "not-a-link")
    try:
        infos = socket.getaddrinfo(p.hostname, None)
    except socket.gaierror:
        raise Friendly(f"There is no website at {p.hostname}. Check the link for typos and try again.",
                       "We couldn't find that website", "no-such-site")
    except (UnicodeError, ValueError):
        raise Friendly("Check the link for typos and try again.", "That doesn't look like a link", "not-a-link")
    for info in infos:
        ip = ipaddress.ip_address(info[4][0])
        if ip.is_private or ip.is_loopback or ip.is_link_local or ip.is_reserved or ip.is_multicast:
            raise Friendly("That link points to a private address, so Reelpack can't open it.",
                           "We can't open that link", "private-address")


def site_name(host):
    for d, n in BLOCKED.items():
        if host == d or host.endswith("." + d):
            return n
    return host[4:] if host.startswith("www.") else host


def check_allowed(url):
    h = host_of(url)
    if host_match(h, BLOCKED):
        n = site_name(h)
        raise Friendly(f"This link goes to {n}, which doesn't allow its videos to be downloaded by tools like "
                       "this one, so no zip was made. Try a link from another site.",
                       f"{n} links don't work here", "blocked-site:" + n.replace(" ", ""))


def _guard(request):
    """Runs before every request, so also on each redirect."""
    check_public(str(request.url))
    check_allowed(str(request.url))
    if host_match(host_of(str(request.url)), ["wikimedia.org", "wikipedia.org"]):
        request.headers["User-Agent"] = WIKI_UA


def client(**kw):
    kw.setdefault("headers", {"User-Agent": UA, "Accept-Language": "en-US,en;q=0.9"})
    return httpx.Client(follow_redirects=True, event_hooks={"request": [_guard]}, **kw)


def unwrap(url):
    """google.com/url?q=... and similar: the real address is in the link itself."""
    p = urlparse(url)
    h = host_of(url)
    if re.search(r"(^|\.)google\.[a-z.]{2,6}$", h) and p.path in ("/url", "/goto"):
        q = parse_qs(p.query)
        for k in ("q", "url"):
            if q.get(k, [""])[0].startswith(("http://", "https://")):
                return q[k][0]
    return url


# ---------------------------------------------------------------- discovery
def fetch_page(url, referer=None, hops=0):
    with client(timeout=25) as c:
        with c.stream("GET", url, headers={"Referer": referer} if referer else None) as r:
            ctype = r.headers.get("content-type", "").split(";")[0].strip().lower()
            final = str(r.url)
            if r.status_code >= 400:
                n, code = site_name(host_of(final)), r.status_code
                if code in (404, 410):
                    raise Friendly(f"{n} says this page doesn't exist ({code}). Copy the link again and retry.",
                                   "That page is gone", f"http-{code}")
                if code in (401, 402, 403, 406, 429, 451):
                    raise Friendly(f"{n} refused to let Reelpack open this page (error {code}). Some sites turn "
                                   "away every download tool, even when the page opens fine in your browser. "
                                   "Try a link from another site.", f"{n} turned us away", f"http-{code}")
                raise Friendly(f"{n} answered with an error ({code}). Try again in a few minutes.",
                               f"{n} isn't answering properly", f"http-{code}")
            if ctype.startswith("video/") or ctype in ("application/vnd.apple.mpegurl", "application/x-mpegurl"):
                return final, ctype, None
            body = b""
            for chunk in r.iter_bytes():
                body += chunk
                if len(body) > 6_000_000:
                    break
            text = body.decode(r.encoding or "utf-8", "replace")
    m = re.search(r"<meta\b[^>]*http-equiv\s*=\s*[\"']?refresh[^>]*?url\s*=\s*['\"]?([^\"'> ]+)", text[:20000], re.I)
    if m and hops < 2 and len(text) < 20000:  # a bare "you are being redirected" page
        nxt = clean(m.group(1), final)
        if nxt and nxt != final:
            return fetch_page(nxt, referer, hops + 1)
    return final, ctype, text


def clean(u, base):
    u = html.unescape(u.strip().strip("'\"")).replace("\\/", "/").replace("\\u0026", "&")
    if u.startswith("//"):
        u = "https:" + u
    u = urljoin(base, u)
    return u if u.startswith(("http://", "https://")) else None


def is_video_url(u):
    path = unquote(urlparse(u).path).lower()
    if "favicon" in path or AD_VIDEO.match(u):
        return False
    if "/wiki/" in path or "special:" in path or "/w/index.php" in path:
        return False  # wiki pages named after a file, e.g. File:Clip.webm
    return path.endswith(VIDEO_EXT + HLS_EXT)


def file_key(u):
    parts = [p for p in unquote(urlparse(u).path).lower().split("/") if p]
    if not parts:
        return u
    if "transcoded" in parts and len(parts) >= 2:
        return parts[-2]  # .../transcoded/x/xy/Name.webm/Name.webm.480p.webm
    return parts[-1]


def scrape(page_url, text):
    found = []

    keys = set()

    def add(u, title=None):
        u = clean(u, page_url) if u else None
        if not u or host_match(host_of(u), BLOCKED) or AD_VIDEO.match(u):
            return
        k = file_key(u)
        if u in [f["url"] for f in found] or k in keys:
            return
        keys.add(k)
        found.append({"url": u, "title": title})

    def attr(tag, name):
        m = re.search(r"\b" + name + r"\s*=\s*([\"'])(.*?)\1", tag, re.I | re.S)
        return m.group(2) if m else None

    def score(tag):
        u = attr(tag, "src") or ""
        path = urlparse(html.unescape(u)).path.lower()
        h = attr(tag, "data-height") or attr(tag, "height") or attr(tag, "res") or attr(tag, "size") or ""
        h = int(h) if h.isdigit() else 0
        hs = h if 0 < h <= 1080 else (0 if h == 0 else -1)
        e = os.path.splitext(path)[1]
        ext = 3 if e == ".mp4" else 2 if e == ".webm" else 1 if e in VIDEO_EXT + HLS_EXT else 0
        return (ext > 0, hs, ext)

    # one file per <video> element: its alternate <source>s are the same video
    for m in re.finditer(r"<video\b([^>]*)>(.*?)</video>", text, re.I | re.S):
        tags = ["<v " + m.group(1) + ">"] + re.findall(r"<source\b[^>]*>", m.group(2), re.I)
        tags = [t for t in tags if (attr(t, "src") or "") and not attr(t, "src").startswith(("blob:", "data:"))]
        if tags:
            best = max(tags, key=score)
            title = attr("<v " + m.group(1) + ">", "data-mwtitle") or attr("<v " + m.group(1) + ">", "title")
            add(attr(best, "src"), title)
    for m in re.finditer(r"<meta\b[^>]+>", text, re.I):
        tag = m.group(0)
        prop = re.search(r"(?:property|name)\s*=\s*[\"']([^\"']+)", tag, re.I)
        cont = re.search(r"content\s*=\s*[\"']([^\"']+)", tag, re.I)
        if prop and cont and prop.group(1).lower() in (
                "og:video", "og:video:url", "og:video:secure_url", "twitter:player:stream"):
            if is_video_url(cont.group(1)) or "video" in prop.group(1).lower():
                if is_video_url(cont.group(1)):
                    add(cont.group(1))
    for m in re.finditer(r"\"contentUrl\"\s*:\s*\"([^\"]+)\"", text):
        if is_video_url(m.group(1)):
            add(m.group(1))
    for m in re.finditer(r"<a\b[^>]*?\bhref\s*=\s*([\"'])(.*?)\1", text, re.I | re.S):
        if is_video_url(clean(m.group(2), page_url) or ""):
            add(m.group(2))
    # bare links inside scripts / JSON
    for m in re.finditer(r"(https?:(?:\\?/){2}[^\s\"'<>()]+?\.(?:mp4|webm|mov|m4v|m3u8)(?:\?[^\s\"'<>()\\]*)?)(?=[\"'\s<>)\\])",
                         text, re.I):
        if is_video_url(clean(m.group(1), page_url) or ""):
            add(m.group(1))
    return best_sizes(found)


SIZE = re.compile(r"[-_.]?(?:\d{3,4}x)?(240|360|480|540|576|720|1080|1440|2160)(?:p(?:24|25|30|50|60)?)?(?=$|[-_.])", re.I)


def best_sizes(found):
    """The same film offered in several sizes: keep the best, up to 1080p; the rest are spares.
    Only files in one folder whose names differ in nothing but the size count as the same film."""
    groups, order = {}, []
    for f in found:
        path = unquote(urlparse(f["url"]).path)
        folder, name = path.rsplit("/", 1) if "/" in path else ("", path)
        stem, ext = os.path.splitext(name)
        sizes = SIZE.findall(stem)
        if len(sizes) == 1:
            k = (host_of(f["url"]), folder, SIZE.sub("", stem).lower())
            h = int(sizes[0])
        else:
            k, h = (f["url"],), 0
        if k not in groups:
            groups[k] = []
            order.append(k)
        groups[k].append(((h if h <= 1080 else 1080 - h, ext.lower() == ".mp4"), f))
    out = []
    for k in order:
        fs = [f for _, f in sorted(groups[k], key=lambda t: t[0], reverse=True)]
        out.append(dict(fs[0], spares=[f["url"] for f in fs[1:]]))
    return out


def frames(page_url, text):
    """Addresses of players the page embeds in iframes."""
    out = []
    for m in re.finditer(r"<iframe\b[^>]*>", text, re.I):
        for a in ("src", "data-src", "data-lazy-src", "data-litespeed-src"):
            v = re.search(r"(?<![\w-])" + a + r"\s*=\s*([\"'])(.*?)\1", m.group(0), re.I | re.S)
            u = clean(v.group(2), page_url) if v and v.group(2).strip() else None
            if u and u not in out and u != page_url:
                out.append(u)
    return out


def ytdlp_info(url, extractors):
    if yt_dlp is None:
        return []
    opts = {"quiet": True, "no_warnings": True, "logger": Silent(), "skip_download": True, "noplaylist": False,
            "allowed_extractors": extractors, "playlistend": MAX_VIDEOS, "socket_timeout": 20,
            "extract_flat": False, "http_headers": {"User-Agent": UA}}
    try:
        with yt_dlp.YoutubeDL(opts) as y:
            info = y.extract_info(url, download=False)
    except Exception:
        return []
    entries = info.get("entries") if info else None
    items = []
    for e in (list(entries) if entries else [info]):
        if not e:
            continue
        if host_match(host_of(e.get("webpage_url") or e.get("url") or ""), BLOCKED):
            continue
        items.append({"url": e.get("webpage_url") or e.get("original_url") or url, "title": e.get("title"),
                      "ytdlp": True, "extractors": extractors, "info": e})
    return items[:MAX_VIDEOS]


def archive_items(final):
    """archive.org: one file per film (an item lists each film in several formats)."""
    m = re.match(r"/(?:details|download|embed)/([^/?#]+)", urlparse(final).path)
    if not m:
        return []
    ident = m.group(1)
    try:
        with httpx.Client(timeout=30, headers={"User-Agent": UA}, follow_redirects=True) as c:
            files = c.get(f"https://archive.org/metadata/{quote(ident)}").json().get("files") or []
    except Exception:
        return []
    groups = {}
    for f in files:
        name = f.get("name") or ""
        if ".thumbs/" in name or not name.lower().endswith(VIDEO_EXT):
            continue
        orig = f.get("original") or ""
        key = orig if f.get("source") == "derivative" and orig.lower().endswith(VIDEO_EXT) else name
        groups.setdefault(os.path.splitext(key)[0].lower(), []).append(f)
    items = []
    for key, fs in groups.items():
        def rank(f):
            n, fmt = f["name"].lower(), (f.get("format") or "").lower()
            size = int(f.get("size") or 0)
            fits = size <= MAX_FILE
            return (fits, n.endswith(".mp4"), "h.264" in fmt, -size if not n.endswith(".mp4") else size)
        best = max(fs, key=rank)
        items.append({"url": f"https://archive.org/download/{quote(ident)}/{quote(best['name'])}",
                      "title": best["name"].rsplit("/", 1)[-1]})
    return items[:MAX_VIDEOS]


def nasa_items(final):
    """images.nasa.gov builds its pages by script; NASA's public API lists the files."""
    m = re.match(r"/details/([^/?#]+)", urlparse(final).path)
    if not m:
        return []
    ident = unquote(m.group(1))
    try:
        with client(timeout=30) as c:
            r = c.get(f"https://images-api.nasa.gov/asset/{quote(ident)}").json()
        hrefs = [i["href"].replace("http://", "https://", 1) for i in r["collection"]["items"]]
    except Exception:
        return []
    vids = [h for h in hrefs if h.lower().endswith((".mp4", ".mov"))]
    rank = ["~large.mp4", "~medium.mp4", "~orig.mp4", "~small.mp4", "~mobile.mp4"]
    vids.sort(key=lambda h: next((i for i, e in enumerate(rank) if h.lower().endswith(e)), 9))
    return [{"url": quote(vids[0], safe=":/%~"), "title": ident, "spares": [quote(v, safe=":/%~") for v in vids[1:3]]}] if vids else []


def mixkit_items(final, items):
    """Mixkit's terms forbid tools that download its clips in bulk: one clip page, one clip."""
    m = re.search(r"-(\d+)/?$", urlparse(final).path)
    if not m:
        raise Friendly("Mixkit doesn't allow tools to download its clips in bulk. Open one clip on Mixkit and "
                       "paste the link of that clip's own page.", "One Mixkit clip at a time", "mixkit-list")
    return [i for i in items if f"/{m.group(1)}/" in i["url"]][:1]


def discover(job):
    final, ctype, text = fetch_page(unwrap(job["url"]))
    check_allowed(final)
    job["page"] = final
    if text is None or is_video_url(final):
        return [{"url": final, "title": None}]
    h = host_of(final)
    if host_match(h, ["archive.org"]):
        items = archive_items(final)
        if items:
            return items
    if h == "images.nasa.gov":
        items = nasa_items(final)
        if items:
            return items
    items = scrape(final, text)
    if host_match(h, ["mixkit.co"]):
        items = mixkit_items(final, items)
    embeds = frames(final, text)
    seen = {i["url"] for i in items}
    barred = []
    for fr in [e for e in embeds if not host_match(host_of(e), BLOCKED)][:6]:
        if len(items) >= MAX_VIDEOS:
            break
        if host_match(host_of(fr), ["googletagmanager.com", "doubleclick.net", "google.com", "recaptcha.net"]):
            continue
        try:
            ffinal, _, ftext = fetch_page(fr, referer=final)
            more = [{"url": ffinal, "title": None}] if ftext is None else (
                archive_items(ffinal) if host_match(host_of(ffinal), ["archive.org"]) else scrape(ffinal, ftext))
        except Exception:
            continue
        for it in more:
            if it["url"] not in seen:
                seen.add(it["url"])
                items.append(it)
    if not items:
        items = [i for i in ytdlp_info(final, YTDLP_GENERIC) if not AD_VIDEO.match(i["info"].get("url") or "")]
    if not items:
        for e in embeds:
            if host_match(host_of(e), BLOCKED) and site_name(host_of(e)) not in barred:
                barred.append(site_name(host_of(e)))
        if not barred and re.search(r"youtube(?:-nocookie)?\.com(?:\\?/)+embed|ytimg\.com(?:\\?/)+vi(?:_webp)?(?:\\?/)", text):
            barred = ["YouTube"]
        if barred:
            n = " and ".join(barred[:2])
            raise Friendly(f"The video on this page is played from {n}, which doesn't allow downloads by tools "
                           "like this one, so no zip was made.", f"That video is on {n}", "embed-blocked")
    return items[:MAX_VIDEOS]


# ---------------------------------------------------------------- download
def safe_name(s, fallback):
    s = re.sub(r"[^\w\-. ()]+", "_", (s or "").strip())[:80].strip("._ ")
    return s or fallback


def probe(path):
    try:
        out = subprocess.run(["ffprobe", "-v", "error", "-show_entries", "format=duration:stream=codec_type",
                              "-of", "json", path], capture_output=True, text=True, timeout=60)
        d = json.loads(out.stdout or "{}")
        has_video = any(s.get("codec_type") == "video" for s in d.get("streams", []))
        dur = float(d.get("format", {}).get("duration") or 0)
        return has_video, dur
    except Exception:
        return False, 0


def download_direct(job, item, dest_base, budget):
    u = item["url"]
    check_public(u)
    check_allowed(u)
    if urlparse(u).path.lower().endswith(".m3u8"):
        out = dest_base + ".mp4"
        cmd = ["ffmpeg", "-nostdin", "-y", "-loglevel", "error", "-user_agent", UA,
               "-protocol_whitelist", "http,https,tcp,tls,crypto", "-i", u,
               "-c", "copy", "-bsf:a", "aac_adtstoasc", "-fs", str(min(budget, MAX_FILE)), out]
        subprocess.run(cmd, timeout=JOB_TIMEOUT, capture_output=True)
        return out if os.path.exists(out) else None
    ext = os.path.splitext(unquote(urlparse(u).path))[1].lower()
    if ext not in VIDEO_EXT:
        ext = ".mp4"
    out = dest_base + ext
    got = 0
    with client(timeout=60, headers={"User-Agent": UA, "Referer": job["page"]}) as c:
        with c.stream("GET", u) as r:
            if r.status_code >= 400:
                return None
            ctype = r.headers.get("content-type", "").lower()
            if ctype.startswith("text/html"):
                return None
            with open(out, "wb") as f:
                for chunk in r.iter_bytes(1 << 16):
                    got += len(chunk)
                    if got > min(budget, MAX_FILE):
                        f.close()
                        os.remove(out)
                        raise Friendly("too_big")
                    f.write(chunk)
                    item["bytes"] = got
    return out


def download_ytdlp(job, item, dest_base, budget):
    def hook(d):
        if d.get("downloaded_bytes"):
            item["bytes"] = d["downloaded_bytes"]
    opts = {"quiet": True, "no_warnings": True, "logger": Silent(), "allowed_extractors": item["extractors"],
            "outtmpl": dest_base + ".%(ext)s", "noplaylist": True, "socket_timeout": 30,
            "format": "bv*[ext=mp4]+ba[ext=m4a]/b[ext=mp4]/bv*+ba/b", "merge_output_format": "mp4",
            "max_filesize": min(budget, MAX_FILE), "progress_hooks": [hook],
            "http_headers": {"User-Agent": UA}, "concurrent_fragment_downloads": 2,
            "postprocessor_args": {"default": ["-threads", "2"]}}
    with yt_dlp.YoutubeDL(opts) as y:
        y.process_ie_result(dict(item["info"]), download=True)
    d = os.path.dirname(dest_base)
    for fn in os.listdir(d):
        p = os.path.join(d, fn)
        if p.startswith(dest_base + ".") and not fn.endswith((".part", ".ytdl")) and os.path.isfile(p):
            return p
    return None


def run_job(job_id):
    job = JOBS[job_id]
    job["page"] = job["url"]
    host, outcome = host_of(job["url"]), "error"
    jdir = os.path.join(WORK, job_id)
    os.makedirs(jdir, exist_ok=True)
    try:
        job["state"] = "finding"
        check_public(job["url"])
        check_allowed(job["url"])
        items = discover(job)
        if not items:
            raise Friendly("The page opened, but there was no video file in it that Reelpack can read. Photos, maps and "
                           "plain web pages have nothing to zip. If this is a "
                           "list of videos, open one of them and paste that page's link instead.",
                           "No video found on that page", "no-video")
        for n, it in enumerate(items, 1):  # streams are named by a long code: say something readable
            if not it.get("title") and urlparse(it["url"]).path.lower().endswith(".m3u8"):
                it["title"] = f"{site_name(host_of(job['page']))} video {n}"
        job["items"] = [{"title": it.get("title") or os.path.basename(unquote(urlparse(it["url"]).path)) or "video",
                         "status": "waiting", "bytes": 0} for it in items]
        job["state"] = "downloading"
        files, used, started = [], 0, time.time()
        names = set()
        hashes = set()
        for i, it in enumerate(items):
            view = job["items"][i]
            view["status"] = "downloading"
            if time.time() - started > JOB_TIMEOUT:
                view["status"] = "skipped"
                continue
            base = os.path.join(jdir, f"{i + 1:02d}")
            if MAX_TOTAL - used <= 0:
                view["status"] = "too big"
                continue
            try:
                fn = download_ytdlp if it.get("ytdlp") else download_direct
                path, big = None, False
                for u in [it["url"]] + (it.get("spares") or []):
                    try:
                        path = fn(job, _Live(dict(it, url=u), view), base, MAX_TOTAL - used)
                    except Friendly as e:  # too big: a smaller size of the same film may fit
                        if str(e) != "too_big":
                            raise
                        big = True
                    if path:
                        break
                if not path and big:
                    raise Friendly("too_big")
            except Friendly as e:
                view["status"] = "too big" if str(e) == "too_big" else "failed"
                continue
            except Exception:
                view["status"] = "failed"
                continue
            if not path:
                view["status"] = "failed"
                continue
            ok, dur = probe(path)
            if not ok or dur <= 0:
                view["status"] = "not a video"
                if path and os.path.exists(path):
                    os.remove(path)
                continue
            size = os.path.getsize(path)
            h = hashlib.sha1()
            with open(path, "rb") as fh:
                for ch in iter(lambda: fh.read(1 << 20), b""):
                    h.update(ch)
            if h.hexdigest() in hashes:
                os.remove(path)
                view.update(status="duplicate")
                continue
            hashes.add(h.hexdigest())
            used += size
            ext = os.path.splitext(path)[1]
            stem, e2 = os.path.splitext(view["title"] or "")
            name = safe_name(stem if e2.lower() in VIDEO_EXT + HLS_EXT else view["title"], f"video-{i + 1}")
            n, k = name, 2
            while (n + ext).lower() in names:
                n, k = f"{name}-{k}", k + 1
            names.add((n + ext).lower())
            files.append((path, n + ext))
            view.update(status="done", bytes=size, seconds=round(dur))
        if not files:
            if all(v["status"] == "too big" for v in job["items"]):
                raise Friendly("Reelpack found the video, but it is over the limit of 1 GB per video.",
                               "That video is too big", "too-big")
            raise Friendly("Reelpack found a video on that page, but the site wouldn't hand over the file. "
                           "Try a link from another site.", "The site wouldn't give us the video", "file-refused")
        job["state"] = "zipping"
        zname = safe_name(host_of(job["page"]).replace("www.", ""), "videos") + "-videos.zip"
        zpath = os.path.join(jdir, "pack.zip")
        with zipfile.ZipFile(zpath, "w", zipfile.ZIP_STORED, allowZip64=True) as z:
            for p, n in files:
                z.write(p, n)
                os.remove(p)
        job.update(state="ready", zip=zpath, zip_name=zname, zip_bytes=os.path.getsize(zpath),
                   count=len(files))
        outcome = f"ready-{len(files)}"
    except Friendly as e:
        outcome = e.code
        job.update(state="error", error=str(e), title=e.title or "No zip this time")
    except httpx.HTTPError as e:
        outcome = type(e).__name__
        job.update(state="error", title="That website didn't answer",
                   error=f"{site_name(host)} took too long or dropped the connection. Try again in a few minutes.")
    except Exception as e:
        outcome = "bug-" + type(e).__name__
        job.update(state="error", title="Something went wrong on our side",
                   error="Reelpack stumbled while reading that page. Please try again.")
    finally:
        log(host, outcome)
        job["ended"] = time.time()
        if job["state"] != "ready":
            shutil.rmtree(jdir, ignore_errors=True)


class _Live(dict):
    """The item dict for a download, writing its byte count into the visible view."""
    def __init__(self, src, view):
        super().__init__(src)
        self._view = view

    def __setitem__(self, k, v):
        super().__setitem__(k, v)
        if k == "bytes":
            self._view["bytes"] = v


def janitor():
    while True:
        time.sleep(60)
        now = time.time()
        with LOCK:
            for jid, j in list(JOBS.items()):
                if j.get("ended") and now - j["ended"] > JOB_TTL:
                    shutil.rmtree(os.path.join(WORK, jid), ignore_errors=True)
                    JOBS.pop(jid, None)


# ---------------------------------------------------------------- web
class JobIn(BaseModel):
    url: str


@app.on_event("startup")
def _start():
    shutil.rmtree(WORK, ignore_errors=True)
    os.makedirs(WORK, exist_ok=True)
    threading.Thread(target=janitor, daemon=True).start()


def pick_link(s):
    """The first link in whatever was pasted: with words around it, or without https://."""
    s = s.strip()[:4000]
    m = re.search(r"https?://[^\s<>\"']+", s, re.I)
    if not m:
        m = re.search(r"(?<![\w@.-])(?:[a-z0-9-]+\.)+[a-z]{2,}(?::\d+)?(?:/[^\s<>\"']*)?", s, re.I)
    if not m:
        return s
    u = m.group(0).rstrip(".,;:!?*")
    while u.endswith(")") and u.count(")") > u.count("("):
        u = u[:-1]
    return u if re.match(r"https?://", u, re.I) else "https://" + u


@app.post("/api/jobs")
def create_job(body: JobIn):
    url = pick_link(body.url)
    active = sum(1 for j in JOBS.values() if j["state"] in ("queued", "finding", "downloading", "zipping"))
    if active >= 6:
        return JSONResponse({"error": "Reelpack is busy right now. Please try again in a few minutes."}, 429)
    jid = uuid.uuid4().hex
    with LOCK:
        JOBS[jid] = {"url": url, "state": "queued", "items": [], "created": time.time()}
    POOL.submit(run_job, jid)
    return {"id": jid}


@app.get("/api/jobs/{jid}")
def job_status(jid: str):
    j = JOBS.get(jid)
    if not j:
        raise HTTPException(404, "This download has expired. Paste the link again.")
    return {k: j.get(k) for k in ("state", "items", "title", "error", "zip_name", "zip_bytes", "count")}


@app.get("/api/jobs/{jid}/zip")
def job_zip(jid: str):
    j = JOBS.get(jid)
    if not j or j.get("state") != "ready" or not os.path.exists(j.get("zip", "")):
        raise HTTPException(404, "This download has expired. Paste the link again.")
    return FileResponse(j["zip"], media_type="application/zip", filename=j["zip_name"])


@app.get("/healthz")
def health(mem: int = 0):
    out = {"ok": True}
    if mem:
        stat = {}
        for f in ("memory.current", "memory.peak", "memory.max"):
            try:
                stat[f] = open("/sys/fs/cgroup/" + f).read().strip()
            except Exception:
                pass
        try:
            for line in open("/sys/fs/cgroup/memory.stat"):
                k, v = line.split()
                if k in ("anon", "file", "shmem", "file_dirty", "file_writeback", "active_file", "inactive_file"):
                    stat[k] = int(v)
        except Exception:
            pass
        try:
            for line in open("/proc/mounts"):
                parts = line.split()
                if parts[1] in ("/", "/tmp"):
                    stat["mount " + parts[1]] = parts[2]
        except Exception:
            pass
        out["mem"] = stat
    return out


@app.middleware("http")
async def fresh(request, call_next):
    """Phones must not keep an old copy of the page after an update."""
    resp = await call_next(request)
    if not request.url.path.endswith("/zip"):
        resp.headers["Cache-Control"] = "no-cache"
    return resp


app.mount("/", StaticFiles(directory=os.path.join(os.path.dirname(__file__), "static"), html=True), name="static")
