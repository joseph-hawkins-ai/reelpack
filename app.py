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
from urllib.parse import quote, urljoin, urlparse, unquote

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
VIDEO_EXT = (".mp4", ".webm", ".mov", ".m4v", ".mkv", ".ogv", ".ogg", ".avi", ".3gp", ".mpg", ".mpeg", ".ts")
HLS_EXT = (".m3u8",)

# Sites whose terms forbid downloading: we refuse them outright.
BLOCKED = [
    "youtube.com", "youtu.be", "youtube-nocookie.com", "tiktok.com", "instagram.com",
    "facebook.com", "fb.watch", "fbcdn.net", "twitter.com", "x.com", "twimg.com",
    "netflix.com", "hulu.com", "disneyplus.com", "primevideo.com", "amazon.com",
    "max.com", "hbomax.com", "twitch.tv", "snapchat.com", "linkedin.com",
    "pinterest.com", "reddit.com", "redd.it", "threads.net", "threads.com", "spotify.com",
    "dailymotion.com", "bilibili.com", "kick.com", "rumble.com", "patreon.com",
    "onlyfans.com", "googlevideo.com", "apple.com", "paramountplus.com", "peacocktv.com",
]
# yt-dlp extractors we allow: its generic one plus sites that permit downloads.
YTDLP_SITES = {
    "archive.org": ["ArchiveOrg"],
    "ted.com": ["TedTalk", "TedEmbed", "TedSeries", "TedPlaylist"],
    "vimeo.com": ["Vimeo", "VimeoOnDemand", "VimeoUser", "VimeoAlbum", "VimeoChannel", "VimeoGroups", "VimeoShowcase"],
}
YTDLP_GENERIC = ["Generic"]

app = FastAPI(title="Reelpack")
JOBS = {}
LOCK = threading.Lock()
POOL = ThreadPoolExecutor(max_workers=2)


class Friendly(Exception):
    pass


# ---------------------------------------------------------------- safety
def host_of(url):
    return (urlparse(url).hostname or "").lower().rstrip(".")


def host_match(host, domains):
    return any(host == d or host.endswith("." + d) for d in domains)


def check_public(url):
    p = urlparse(url)
    if p.scheme not in ("http", "https") or not p.hostname:
        raise Friendly("That doesn't look like a web link. Paste a full address starting with https://")
    try:
        infos = socket.getaddrinfo(p.hostname, None)
    except socket.gaierror:
        raise Friendly("We couldn't find that website. Check the link for typos and try again.")
    for info in infos:
        ip = ipaddress.ip_address(info[4][0])
        if ip.is_private or ip.is_loopback or ip.is_link_local or ip.is_reserved or ip.is_multicast:
            raise Friendly("That link points to a private address, so we can't open it.")


def check_allowed(url):
    h = host_of(url)
    if host_match(h, BLOCKED):
        raise Friendly(
            "That site doesn't allow its videos to be downloaded, so Reelpack can't take them. "
            "Try a page where the video is offered for download.")


# ---------------------------------------------------------------- discovery
def fetch_page(url):
    with httpx.Client(follow_redirects=True, timeout=25, headers={"User-Agent": UA,
                      "Accept-Language": "en-US,en;q=0.9"}) as c:
        with c.stream("GET", url) as r:
            ctype = r.headers.get("content-type", "").split(";")[0].strip().lower()
            final = str(r.url)
            if r.status_code >= 400:
                raise Friendly(f"The website answered with an error ({r.status_code}). "
                               "Check the link opens in your browser, then try again.")
            if ctype.startswith("video/") or ctype in ("application/vnd.apple.mpegurl", "application/x-mpegurl"):
                return final, ctype, None
            body = b""
            for chunk in r.iter_bytes():
                body += chunk
                if len(body) > 6_000_000:
                    break
            return final, ctype, body.decode(r.encoding or "utf-8", "replace")


def clean(u, base):
    u = html.unescape(u.strip().strip("'\"")).replace("\\/", "/").replace("\\u0026", "&")
    if u.startswith("//"):
        u = "https:" + u
    u = urljoin(base, u)
    return u if u.startswith(("http://", "https://")) else None


def is_video_url(u):
    path = unquote(urlparse(u).path).lower()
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
        if not u or host_match(host_of(u), BLOCKED):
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
    # prefer mp4 over m3u8 duplicates of the same stream; keep order
    return found


def ytdlp_info(url, extractors):
    if yt_dlp is None:
        return []
    opts = {"quiet": True, "no_warnings": True, "skip_download": True, "noplaylist": False,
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


def discover(url):
    final, ctype, text = fetch_page(url)
    check_allowed(final)
    if text is None or is_video_url(final):
        return [{"url": final, "title": None}]
    h = host_of(final)
    if host_match(h, ["archive.org"]):
        items = archive_items(final)
        if items:
            return items
    for dom, ex in YTDLP_SITES.items():
        if host_match(h, [dom]):
            items = ytdlp_info(final, ex)
            if items:
                return items
    items = scrape(final, text)
    if not items:
        items = ytdlp_info(final, YTDLP_GENERIC)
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
    if urlparse(u).path.lower().endswith(".m3u8"):
        out = dest_base + ".mp4"
        cmd = ["ffmpeg", "-nostdin", "-y", "-loglevel", "error", "-user_agent", UA, "-i", u,
               "-c", "copy", "-bsf:a", "aac_adtstoasc", "-fs", str(min(budget, MAX_FILE)), out]
        subprocess.run(cmd, timeout=JOB_TIMEOUT, capture_output=True)
        return out if os.path.exists(out) else None
    ext = os.path.splitext(unquote(urlparse(u).path))[1].lower()
    if ext not in VIDEO_EXT:
        ext = ".mp4"
    out = dest_base + ext
    got = 0
    with httpx.Client(follow_redirects=True, timeout=60, headers={"User-Agent": UA, "Referer": job["url"]}) as c:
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
    opts = {"quiet": True, "no_warnings": True, "allowed_extractors": item["extractors"],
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
    jdir = os.path.join(WORK, job_id)
    os.makedirs(jdir, exist_ok=True)
    try:
        job["state"] = "finding"
        check_public(job["url"])
        check_allowed(job["url"])
        items = discover(job["url"])
        if not items:
            raise Friendly("We couldn't find any video on that page. Some sites hide their videos "
                           "or don't allow downloads. Try the link to the video itself if you have it.")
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
                path = fn(job, _Live(it, view), base, MAX_TOTAL - used)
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
            name = safe_name(view["title"].rsplit(".", 1)[0] if view["title"] else "", f"video-{i + 1}")
            n, k = name, 2
            while (n + ext).lower() in names:
                n, k = f"{name}-{k}", k + 1
            names.add((n + ext).lower())
            files.append((path, n + ext))
            view.update(status="done", bytes=size, seconds=round(dur))
        if not files:
            raise Friendly("We found videos on that page but none could be downloaded. "
                           "The site may block downloads or the files may be too large.")
        job["state"] = "zipping"
        zname = safe_name(host_of(job["url"]).replace("www.", ""), "videos") + "-videos.zip"
        zpath = os.path.join(jdir, "pack.zip")
        with zipfile.ZipFile(zpath, "w", zipfile.ZIP_STORED, allowZip64=True) as z:
            for p, n in files:
                z.write(p, n)
                os.remove(p)
        job.update(state="ready", zip=zpath, zip_name=zname, zip_bytes=os.path.getsize(zpath),
                   count=len(files))
    except Friendly as e:
        job.update(state="error", error=str(e))
    except Exception:
        job.update(state="error", error="Something went wrong on our side while reading that page. Please try again.")
    finally:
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


@app.post("/api/jobs")
def create_job(body: JobIn):
    url = body.url.strip()
    if url and not re.match(r"^[a-z]+://", url, re.I):
        url = "https://" + url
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
    return {k: j.get(k) for k in ("state", "items", "error", "zip_name", "zip_bytes", "count")}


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


app.mount("/", StaticFiles(directory=os.path.join(os.path.dirname(__file__), "static"), html=True), name="static")
