#!/usr/bin/env python3
"""
TubeVault Pro v4.1 - Local YouTube & TikTok Channel Archiver
Features:
- TikTok Profile-to-Single-Video Pipeline (Enumerates profile once via --flat-playlist, then downloads each video
  using the reliable single-video path with 403 cooldown, IPv4 enforcement, and automatic strategy switching)
- Automatic TikTok Anti-403 Recovery (Chrome TLS, Safari TLS, Mobile API, and Cookie-less fallback)
- Nightly yt-dlp + curl_cffi Auto-Updater built into start.bat & Settings
- Per-Video Size Budgets (MB/video) with Smart Quality-Fit & Storage Quotas
- Duration Filters with Minute + Second Precision
- SQLite Media Catalog & Built-in Browser Video Streamer
"""
import collections
import csv
import hmac
import http.cookiejar
import io
import json
import mimetypes
import os
import random
import re
import shutil
import sqlite3
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request
import uuid
import webbrowser
from datetime import datetime, timedelta
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlparse

APP_NAME = "TubeVault Pro"
APP_VERSION = "5.5.6"
HOST = "127.0.0.1"
PORT = int(os.environ.get("TUBEVAULT_PORT", "8765"))
BASE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(BASE, "data")
COOKIE_DIR = os.path.join(DATA, "cookies")
ARCHIVE_DIR = os.path.join(DATA, "archives")
CACHE_DIR = os.path.join(DATA, "cache")
LINKS_DIR = os.path.join(DATA, "links")
CONFIG_PATH = os.path.join(DATA, "config.json")
DB_PATH = os.path.join(DATA, "tubevault.db")
STATIC = os.path.join(BASE, "static")
IS_WIN = os.name == "nt"

MEDIA_EXT = {".mp4", ".mkv", ".webm", ".mov", ".m4a", ".mp3", ".opus", ".ogg", ".flac", ".wav", ".aac"}
ANSI_RE = re.compile(r"\x1b\[[0-9;]*[A-Za-z]")
FILENAME_META_RE = re.compile(r"^(?:(\d{4}-\d{2}-\d{2})\s*-\s*)?(.+?)\s*\[([A-Za-z0-9_-]{6,20})\]$")

PLATFORMS = {
    "youtube": {
        "label": "YouTube",
        "domains": ("youtube.com", "google.com"),
        "login": {"LOGIN_INFO", "SAPISID", "__Secure-3PAPISID", "SID"},
        "auth": {"LOGIN_INFO", "SAPISID", "SID", "__Secure-1PSID", "__Secure-3PSID", "SSID", "__Secure-3PAPISID"},
    },
    "tiktok": {
        "label": "TikTok",
        "domains": ("tiktok.com",),
        "login": {"sessionid", "sessionid_ss", "sid_tt", "sid_guard"},
        "auth": {"sessionid", "sessionid_ss", "sid_tt", "sid_guard"},
    },
}

FILENAME_TEMPLATES = {
    "date_title": "%(upload_date>%Y-%m-%d)s - %(title).150B [%(id)s].%(ext)s",
    "index_date_title": "%(autonumber)04d - %(upload_date>%Y-%m-%d)s - %(title).140B [%(id)s].%(ext)s",
    "year_folder": os.path.join("%(upload_date>%Y)s", "%(upload_date>%Y-%m-%d)s - %(title).150B [%(id)s].%(ext)s"),
    "title_id": "%(title).160B [%(id)s].%(ext)s",
}

QUALITY_MB_PER_MIN = {
    "audio": 1.4,
    "480": 4.2,
    "720": 10.5,
    "1080": 22.0,
    "1440": 52.0,
    "2160": 135.0,
    "best": 35.0,
}

SECUID_RE = re.compile(r"MS4wLjABAAAA[A-Za-z0-9_-]{30,160}")
TT_VIDEO_RE = re.compile(r"^(https?://(?:www\.|m\.)?tiktok\.com/@[^/?#]+)/(?:video|photo)/(\d+)", re.I)
TT_PROFILE_RE = re.compile(r"^(?:https?://(?:www\.|m\.)?tiktok\.com/)?@?([A-Za-z0-9._]+)(?:/(?:videos|reposts|liked|playlists|live|collection(?:/[^/?#]+)?)?)?/?$", re.I)
TT_SHORT_RE = re.compile(r"^https?://(?:vm|vt)\.tiktok\.com/[\w-]+/?", re.I)


def platform_of(url):
    u = (url or "").strip().lower()
    if "tiktok.com" in u or u.startswith("tiktokuser:"):
        return "tiktok"
    return "youtube"


def normalize_tiktok_profile_url(raw_url):
    """Normalizes any TikTok profile/tab/video URL into clean https://www.tiktok.com/@username."""
    u = re.split(r"[?#]", (raw_url or "").strip(), maxsplit=1)[0].rstrip("/")
    if not u:
        return u
    if u.lower().startswith("tiktokuser:"):
        return u
    mv = TT_VIDEO_RE.match(u)
    if mv:
        base_prof = mv.group(1).replace("://m.tiktok.com", "://www.tiktok.com").replace("://tiktok.com", "://www.tiktok.com")
        return base_prof
    mp = TT_PROFILE_RE.match(u)
    if mp:
        handle = mp.group(1).lstrip("@")
        return f"https://www.tiktok.com/@{handle}"
    if not u.startswith("http"):
        u = "https://" + u.lstrip("/")
    u = u.replace("://m.tiktok.com", "://www.tiktok.com").replace("://tiktok.com", "://www.tiktok.com")
    u = re.sub(r"(https://www\.tiktok\.com/@[^/]+)/(?:videos|reposts|liked|playlists|live)$", r"\1", u, flags=re.I)
    return u


TT_BASE = os.environ.get("TUBEVAULT_TT_BASE", "https://www.tiktok.com")
TT_LINK_RE = re.compile(r"https?://(?:www\.|m\.)?tiktok\.com/@([A-Za-z0-9._]+)/video/(\d+)", re.I)


def tt_handle_of(url):
    m = re.search(r"/@([A-Za-z0-9._]+)", url or "")
    return m.group(1) if m else ""


def links_path(cid):
    return os.path.join(LINKS_DIR, f"{cid}.txt")


def read_links(cid):
    """{video id: url} of the TikTok video-link list saved for a channel."""
    try:
        with open(links_path(cid), "r", encoding="utf-8") as f:
            text = f.read()
    except OSError:
        return {}
    return {m.group(2): f"https://www.tiktok.com/@{m.group(1)}/video/{m.group(2)}" for m in TT_LINK_RE.finditer(text)}


def add_links(ch, text, replace=False):
    """Merges pasted TikTok video links into a channel's list. Returns (newly added, total)."""
    found = {} if replace else read_links(ch["id"])
    before = len(found)
    for m in TT_LINK_RE.finditer(text or ""):
        found[m.group(2)] = f"https://www.tiktok.com/@{m.group(1)}/video/{m.group(2)}"
    ordered = [found[k] for k in sorted(found, key=int)]       # TikTok ids grow with time -> oldest first
    tmp = links_path(ch["id"]) + ".tmp"
    with open(tmp, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(ordered) + ("\n" if ordered else ""))
    os.replace(tmp, links_path(ch["id"]))
    with CFG_LOCK:
        ch["tt_links_count"] = len(ordered)
        save_config()
    return len(found) - before, len(ordered)


def videos_from_link_list(ch):
    """Link list -> the same video dicts the profile crawler produces (oldest first)."""
    links = read_links(ch["id"])
    out = []
    for vid in sorted(links, key=int):
        ts = int(vid) >> 32                                      # TikTok ids embed the upload time
        up = datetime.fromtimestamp(ts).strftime("%Y-%m-%d") if 1_400_000_000 < ts < 4_100_000_000 else ""
        out.append({"id": vid, "url": links[vid], "title": vid, "timestamp": ts, "upload_date": up,
                    "duration": 0, "entry": None})
    return out


def _pw_cookies(prof):
    """Cookie file -> Playwright cookie dicts (tiktok.com only)."""
    out = []
    if prof and prof.get("type") == "file" and os.path.isfile(prof.get("path", "")):
        cj = http.cookiejar.MozillaCookieJar()
        try:
            cj.load(prof["path"], ignore_discard=True, ignore_expires=True)
        except Exception:
            return out
        for c in cj:
            if "tiktok.com" not in (c.domain or ""):
                continue
            d = {"name": c.name, "value": c.value or "", "domain": c.domain, "path": c.path or "/", "secure": bool(c.secure)}
            if c.expires:
                d["expires"] = float(c.expires)
            out.append(d)
    return out


def _browser_collect_once(handle, cookies, proxy, quick, known, headless, stop_check, deadline):
    from playwright.sync_api import sync_playwright
    found = {}
    rx = re.compile(rf"/@{re.escape(handle)}/video/(\d{{15,22}})", re.I)
    with sync_playwright() as p:
        browser, last_err = None, None
        for channel in ("chrome", "msedge", None):          # the browser you already have; bundled Chromium last
            try:
                kw = dict(headless=headless, args=["--disable-blink-features=AutomationControlled"],
                          ignore_default_args=["--enable-automation"])
                if channel:
                    kw["channel"] = channel
                if proxy:
                    kw["proxy"] = {"server": proxy}
                browser = p.chromium.launch(**kw)
                break
            except Exception as e:
                last_err = e
        if not browser:
            raise RuntimeError(f"no usable Chrome/Edge found ({last_err})")
        try:
            ctx = browser.new_context(viewport={"width": 1280, "height": 900}, locale="en-US")
            if cookies:
                try:
                    ctx.add_cookies(cookies)
                except Exception:
                    pass
            page = ctx.new_page()
            page.goto(f"{TT_BASE}/@{handle}", wait_until="domcontentloaded", timeout=60000)
            wait_ms = 25000 if headless else 100000          # visible window: time to solve a captcha
            try:
                page.wait_for_selector('a[href*="/video/"]', timeout=wait_ms)
            except Exception:
                return found
            same, last, known_hits = 0, 0, 0
            while same < 8 and time.time() < deadline:
                if stop_check and stop_check():
                    break
                hrefs = page.evaluate("() => [...document.querySelectorAll('a[href*=\"/video/\"]')].map(a => a.href)")
                for h in hrefs:
                    m = rx.search(h or "")
                    if m:
                        found[m.group(1)] = f"https://www.tiktok.com/@{handle}/video/{m.group(1)}"
                if len(found) == last:
                    same += 1
                else:
                    same, last = 0, len(found)
                if quick and known:
                    known_hits = sum(1 for i in found if i in known)
                    if known_hits >= 12 and len(found) - known_hits >= 0:
                        break                               # reached videos we already have
                page.evaluate("window.scrollTo(0, document.body.scrollHeight)")
                page.wait_for_timeout(1500)
        finally:
            try:
                browser.close()
            except Exception:
                pass
    return found


def browser_collect(ch, quick=False, known=None, stop_check=None, max_seconds=420):
    """Reads a TikTok profile's video links with a real browser (installed Chrome/Edge + your TikTok cookies).
    Tries invisible first; if that finds nothing, retries with a visible window (lets you solve a captcha)."""
    handle = tt_handle_of(ch.get("url", ""))
    if not handle:
        return {}
    prof = pick_profile(ch, "tiktok")
    cookies = _pw_cookies(prof)
    px = resolve_proxy() or None
    deadline = time.time() + max_seconds
    for headless in (True, False):
        found = _browser_collect_once(handle, cookies, px, quick, known or set(), headless, stop_check, deadline)
        if found or (stop_check and stop_check()):
            return found
        log("info", "Invisible browser found no videos - retrying with a visible window (solve any captcha shown)", ch["name"])
    return {}


COLLECTOR_JS = r'''(async()=>{const U="http://127.0.0.1:__PORT__/api/collect?token=__TOKEN__";const h=((location.pathname.match(/^\/@([^\/]+)/)||[])[1]||"").toLowerCase();const s=new Set();let same=0,last=0;while(same<8){document.querySelectorAll('a[href*="/video/"]').forEach(a=>{const m=a.href.match(/^https:\/\/www\.tiktok\.com\/@([^\/?#]+)\/video\/\d+/);if(m&&(!h||m[1].toLowerCase()===h))s.add(m[0])});window.scrollTo(0,document.body.scrollHeight);await new Promise(r=>setTimeout(r,1500));if(s.size===last)same++;else{same=0;last=s.size}}const t=[...s].join("\n");let sent="";try{await fetch(U,{method:"POST",mode:"no-cors",body:t});sent=" and sent to TubeVault";}catch(e){}try{copy(t)}catch(e){console.log(t)}alert(s.size+" video links copied"+sent+". Open TubeVault to check the channel (or paste into Edit channel > Video links).")})();'''


DEFAULT_SETTINGS = {
    "download_root": os.path.join(os.path.expanduser("~"), "Videos", "TubeVault"),
    "max_parallel": 2,
    "concurrent_fragments": 4,
    "default_quality": "1080",
    "default_videos_per_run": 2,
    "daily_limit": 2,               # videos per profile per day for batch/auto runs (0 = no daily limit)
    "default_download_order": "oldest_first",
    "profile_cache_hours": 6,
    "default_max_video_mb": 0,
    "budget_fit_quality": True,
    "min_free_disk_gb": 5,
    "default_cookie_profile": "",
    "tiktok_bypass_mode": "auto",    # auto | no_cookies | mobile_api
    "sleep_min": 4,
    "sleep_max": 9,
    "retries": 5,
    "rate_limit": "",
    "auto_check_hours": 0,
    "schedule_window_enabled": False,
    "schedule_start": "01:00",
    "schedule_end": "07:00",
    "fast_check": True,
    "filename_template": "date_title",
    "embed_metadata": True,
    "embed_thumbnail": False,
    "embed_chapters": True,
    "write_thumbnail": False,
    "write_description": False,
    "write_info_json": False,
    "subtitles": False,
    "sub_langs": "en",
    "sponsorblock": "off",
    "post_hook_cmd": "",
    "proxy_mode": "auto",
    "proxy_url": "",
    "collect_token": "",
    "auto_check_on_start": True,    # when TubeVault starts, check all profiles for new videos right away
    "tt_browser_discovery": True,   # read TikTok profiles through the installed Chrome/Edge (finds new uploads)
}

for d in (DATA, COOKIE_DIR, ARCHIVE_DIR, CACHE_DIR, LINKS_DIR):
    os.makedirs(d, exist_ok=True)

# --------------------------------------------------------------------------- config

CFG_LOCK = threading.RLock()


def load_config():
    cfg = {"settings": dict(DEFAULT_SETTINGS), "channels": [], "cookie_profiles": []}
    if os.path.exists(CONFIG_PATH):
        try:
            with open(CONFIG_PATH, "r", encoding="utf-8") as f:
                saved = json.load(f)
            cfg["settings"].update(saved.get("settings", {}))
            cfg["channels"] = saved.get("channels", [])
            cfg["cookie_profiles"] = saved.get("cookie_profiles", [])
            changed = False
            for ch in cfg["channels"]:
                if platform_of(ch.get("url")) == "tiktok":
                    fixed = normalize_tiktok_profile_url(ch.get("url", ""))
                    if fixed and fixed != ch.get("url"):
                        ch["url"] = fixed
                        changed = True
            if changed:
                tmp = CONFIG_PATH + ".tmp"
                with open(tmp, "w", encoding="utf-8") as wf:
                    json.dump(cfg, wf, indent=2, ensure_ascii=False)
                os.replace(tmp, CONFIG_PATH)
        except Exception as e:
            shutil.copy(CONFIG_PATH, CONFIG_PATH + ".broken")
            print(f"[!] Could not read config ({e}); backup saved as config.json.broken")
    return cfg


CFG = load_config()


def save_config():
    with CFG_LOCK:
        tmp = CONFIG_PATH + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(CFG, f, indent=2, ensure_ascii=False)
        os.replace(tmp, CONFIG_PATH)


def find_channel(cid):
    return next((c for c in CFG["channels"] if c["id"] == cid), None)


def find_profile(pid):
    return next((p for p in CFG["cookie_profiles"] if p["id"] == pid), None)


# --------------------------------------------------------------------------- SQLite catalog

DB_LOCK = threading.RLock()


def db_conn():
    conn = sqlite3.connect(DB_PATH, timeout=30)
    conn.row_factory = sqlite3.Row
    return conn


def init_db():
    with DB_LOCK:
        with db_conn() as conn:
            conn.execute("""
                CREATE TABLE IF NOT EXISTS videos (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    video_id TEXT,
                    channel_id TEXT,
                    channel_name TEXT,
                    platform TEXT,
                    title TEXT,
                    upload_date TEXT,
                    duration INTEGER DEFAULT 0,
                    filesize INTEGER DEFAULT 0,
                    resolution TEXT DEFAULT '',
                    ext TEXT DEFAULT '',
                    filepath TEXT UNIQUE,
                    downloaded_at REAL
                )
            """)
            conn.execute("CREATE INDEX IF NOT EXISTS idx_videos_channel ON videos(channel_id)")
            conn.execute("CREATE INDEX IF NOT EXISTS idx_videos_dl ON videos(downloaded_at DESC)")
            conn.commit()


init_db()


def record_video(ch, video_id, upload_date, duration, resolution, ext, filepath, title):
    if not filepath or not os.path.isfile(filepath):
        return 0
    try:
        fsize = os.path.getsize(filepath)
    except OSError:
        fsize = 0
    try:
        dur_sec = int(float(duration)) if str(duration).strip() not in ("", "NA", "None") else 0
    except (TypeError, ValueError):
        dur_sec = 0
    clean_ext = (ext or os.path.splitext(filepath)[1].lstrip(".")).lower()
    clean_date = upload_date if upload_date and upload_date != "NA" else ""
    clean_res = resolution if resolution and resolution != "NA" else ""
    with DB_LOCK:
        with db_conn() as conn:
            conn.execute("""
                INSERT INTO videos (video_id, channel_id, channel_name, platform, title, upload_date,
                                    duration, filesize, resolution, ext, filepath, downloaded_at)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                ON CONFLICT(filepath) DO UPDATE SET
                    video_id=excluded.video_id,
                    channel_id=excluded.channel_id,
                    channel_name=excluded.channel_name,
                    title=excluded.title,
                    upload_date=CASE WHEN excluded.upload_date != '' THEN excluded.upload_date ELSE videos.upload_date END,
                    duration=CASE WHEN excluded.duration > 0 THEN excluded.duration ELSE videos.duration END,
                    filesize=excluded.filesize,
                    resolution=CASE WHEN excluded.resolution != '' THEN excluded.resolution ELSE videos.resolution END,
                    ext=excluded.ext
            """, (
                video_id or "",
                ch["id"],
                ch["name"],
                platform_of(ch["url"]),
                title or os.path.basename(filepath),
                clean_date,
                dur_sec,
                fsize,
                clean_res,
                clean_ext,
                os.path.abspath(filepath),
                time.time(),
            ))
            conn.commit()
    return fsize


def sync_library(cid=None):
    channels = [find_channel(cid)] if cid else list(CFG["channels"])
    channels = [c for c in channels if c]
    for ch in channels:
        folder = channel_folder(ch)
        files_count = 0
        total_bytes = 0
        seen_paths = set()
        if os.path.isdir(folder):
            for root, _, names in os.walk(folder):
                for n in names:
                    ext = os.path.splitext(n)[1].lower()
                    if ext not in MEDIA_EXT:
                        continue
                    full = os.path.abspath(os.path.join(root, n))
                    seen_paths.add(full)
                    files_count += 1
                    try:
                        st = os.stat(full)
                        fsize = st.st_size
                        mtime = st.st_mtime
                    except OSError:
                        fsize, mtime = 0, time.time()
                    total_bytes += fsize
                    stem = os.path.splitext(n)[0]
                    m = FILENAME_META_RE.match(stem)
                    up_date = m.group(1) if (m and m.group(1)) else ""
                    title = m.group(2).strip() if m else stem
                    vid_id = m.group(3) if m else ""
                    with DB_LOCK:
                        with db_conn() as conn:
                            row = conn.execute("SELECT id FROM videos WHERE filepath = ?", (full,)).fetchone()
                            if row:
                                conn.execute("UPDATE videos SET filesize = ?, channel_name = ? WHERE id = ?",
                                             (fsize, ch["name"], row["id"]))
                            else:
                                conn.execute("""
                                    INSERT OR IGNORE INTO videos
                                    (video_id, channel_id, channel_name, platform, title, upload_date,
                                     duration, filesize, resolution, ext, filepath, downloaded_at)
                                    VALUES (?, ?, ?, ?, ?, ?, 0, ?, '', ?, ?, ?)
                                """, (vid_id, ch["id"], ch["name"], platform_of(ch["url"]),
                                      title, up_date, fsize, ext.lstrip("."), full, mtime))
                            conn.commit()
        with DB_LOCK:
            with db_conn() as conn:
                rows = conn.execute("SELECT id, filepath FROM videos WHERE channel_id = ?", (ch["id"],)).fetchall()
                to_del = [r["id"] for r in rows if r["filepath"] not in seen_paths and not os.path.exists(r["filepath"])]
                if to_del:
                    conn.executemany("DELETE FROM videos WHERE id = ?", [(i,) for i in to_del])
                    conn.commit()
        STATS[ch["id"]] = {
            "files": files_count,
            "bytes": total_bytes,
            "avg_bytes": int(total_bytes / files_count) if files_count else 0,
        }


def library_summary():
    with DB_LOCK:
        with db_conn() as conn:
            row = conn.execute("""
                SELECT COUNT(*) AS cnt,
                       COALESCE(SUM(filesize), 0) AS total_bytes,
                       COALESCE(AVG(NULLIF(filesize, 0)), 0) AS avg_bytes,
                       COALESCE(SUM(duration), 0) AS total_duration
                FROM videos
            """).fetchone()
    return {
        "count": int(row["cnt"] or 0),
        "total_bytes": int(row["total_bytes"] or 0),
        "avg_bytes": int(row["avg_bytes"] or 0),
        "total_duration": int(row["total_duration"] or 0),
    }


def query_library(q="", channel_id="", platform="", sort="newest", limit=250):
    clauses = []
    params = []
    if q:
        clauses.append("(title LIKE ? OR channel_name LIKE ? OR video_id LIKE ?)")
        like = f"%{q}%"
        params.extend([like, like, like])
    if channel_id:
        clauses.append("channel_id = ?")
        params.append(channel_id)
    if platform and platform != "all":
        clauses.append("platform = ?")
        params.append(platform)
    where = ("WHERE " + " AND ".join(clauses)) if clauses else ""
    order_map = {
        "newest": "downloaded_at DESC, id DESC",
        "upload_desc": "upload_date DESC, id DESC",
        "largest": "filesize DESC",
        "smallest": "filesize ASC",
        "longest": "duration DESC",
    }
    order = order_map.get(sort, "downloaded_at DESC, id DESC")
    with DB_LOCK:
        with db_conn() as conn:
            rows = conn.execute(f"""
                SELECT id, video_id, channel_id, channel_name, platform, title, upload_date,
                       duration, filesize, resolution, ext, filepath, downloaded_at
                FROM videos
                {where}
                ORDER BY {order}
                LIMIT ?
            """, params + [min(max(int(limit), 1), 1000)]).fetchall()
            agg = conn.execute(f"""
                SELECT COUNT(*) AS cnt,
                       COALESCE(SUM(filesize), 0) AS total_bytes,
                       COALESCE(AVG(NULLIF(filesize, 0)), 0) AS avg_bytes
                FROM videos
                {where}
            """, params).fetchone()
    return {
        "items": [dict(r) for r in rows],
        "filtered_count": int(agg["cnt"] or 0),
        "filtered_bytes": int(agg["total_bytes"] or 0),
        "filtered_avg_bytes": int(agg["avg_bytes"] or 0),
    }


# --------------------------------------------------------------------------- logs

LOG = collections.deque(maxlen=3500)
LOG_LOCK = threading.Lock()
_log_id = 0


def log(level, msg, ch=None):
    global _log_id
    with LOG_LOCK:
        _log_id += 1
        LOG.append({"id": _log_id, "t": time.time(), "level": level, "msg": msg, "ch": ch})
    print(f"[{datetime.now():%H:%M:%S}] {level.upper():7} {('[' + ch + '] ') if ch else ''}{msg}")


# --------------------------------------------------------------------------- environment & storage

ENV = {"ytdlp": None, "ffmpeg": False, "js_runtime": None, "impersonate": False, "checked": 0}


def check_env():
    try:
        out = subprocess.run([sys.executable, "-m", "yt_dlp", "--version"], capture_output=True,
                             text=True, timeout=60, **_popen_flags())
        ENV["ytdlp"] = out.stdout.strip() if out.returncode == 0 else None
    except Exception:
        ENV["ytdlp"] = None
    try:
        ENV["impersonate"] = subprocess.run([sys.executable, "-c", "import curl_cffi"], capture_output=True,
                                            timeout=60, **_popen_flags()).returncode == 0
    except Exception:
        ENV["impersonate"] = False
    ENV["ffmpeg"] = bool(shutil.which("ffmpeg"))
    ENV["js_runtime"] = "deno" if shutil.which("deno") else ("node" if shutil.which("node") else None)
    ENV["system_proxy"] = system_proxy()
    ENV["checked"] = time.time()


def disk_info():
    target = CFG["settings"].get("download_root") or BASE
    probe = target
    while probe and not os.path.exists(probe):
        parent = os.path.dirname(probe)
        if parent == probe:
            break
        probe = parent
    try:
        u = shutil.disk_usage(probe or BASE)
        return {
            "path": probe or BASE,
            "total": u.total,
            "used": u.used,
            "free": u.free,
            "pct": round((u.used / u.total) * 100, 1) if u.total else 0,
        }
    except Exception:
        return {"path": target, "total": 0, "used": 0, "free": 0, "pct": 0}


def check_storage_guards(ch):
    s = CFG["settings"]
    min_free_gb = float(s.get("min_free_disk_gb") or 0)
    if min_free_gb > 0:
        d = disk_info()
        if d["free"] > 0 and d["free"] < min_free_gb * (1024 ** 3):
            return False, f"Low disk space ({d['free'] / (1024**3):.1f} GB free < {min_free_gb} GB minimum)"
    cap_gb = float(ch.get("max_channel_gb") or 0)
    if cap_gb > 0:
        cur_bytes = STATS.get(ch["id"], {}).get("bytes", 0)
        if cur_bytes >= cap_gb * (1024 ** 3):
            return False, f"Channel storage quota reached ({cur_bytes / (1024**3):.2f} / {cap_gb} GB)"
    return True, ""


def within_schedule_window():
    s = CFG["settings"]
    if not s.get("schedule_window_enabled"):
        return True
    try:
        sh, sm = map(int, (s.get("schedule_start") or "01:00").split(":"))
        eh, em = map(int, (s.get("schedule_end") or "07:00").split(":"))
        now = datetime.now()
        cur = now.hour * 60 + now.minute
        start_m = sh * 60 + sm
        end_m = eh * 60 + em
        if start_m <= end_m:
            return start_m <= cur <= end_m
        return cur >= start_m or cur <= end_m
    except Exception:
        return True


def system_proxy():
    p = urllib.request.getproxies()
    return p.get("https") or p.get("http") or ""


def resolve_proxy():
    s = CFG["settings"]
    mode = s.get("proxy_mode", "auto")
    if mode == "none":
        return ""
    if mode == "custom":
        return (s.get("proxy_url") or "").strip() or None
    px = system_proxy()
    if px.lower().startswith("https://"):
        return "http://" + px[8:]
    return None


def profile_platforms(prof):
    if not prof:
        return set()
    if prof["type"] != "file":
        return set(PLATFORMS)
    info = inspect_cookie_file(prof["path"])
    return {k for k, v in info.get("platforms", {}).items() if v.get("logged_in")}


def pick_profile(ch, platform):
    s = CFG["settings"]
    pid = ch.get("cookie_profile") if ch else "default"
    if pid is None or pid == "default":
        default = find_profile(s.get("default_cookie_profile"))
        if default and (platform == "youtube" or platform in profile_platforms(default)):
            return default
        for p in CFG["cookie_profiles"]:
            if platform in profile_platforms(p):
                return p
        if platform == "tiktok":
            for p in CFG["cookie_profiles"]:
                if p.get("type") == "file" and "tiktok" in inspect_cookie_file(p["path"]).get("platforms", {}):
                    return p
        return None
    return find_profile(pid) if pid else None


def auth_args(ch, platform=None, no_cookies=False, impersonate_target="chrome"):
    platform = platform or (platform_of(ch["url"]) if ch else "youtube")
    args = []
    prof = None if no_cookies else pick_profile(ch, platform)
    if prof:
        if prof["type"] == "file":
            args += ["--cookies", prof["path"]]
        else:
            spec = prof["browser"] + ((":" + prof["browser_profile"]) if prof.get("browser_profile") else "")
            args += ["--cookies-from-browser", spec]
    px = resolve_proxy()
    if px is not None:
        args += ["--proxy", px]
    if platform == "youtube" and ENV["js_runtime"] == "node":
        args += ["--js-runtimes", "node"]
    if platform == "tiktok":
        args += ["--force-ipv4"]
        if ENV["impersonate"] and impersonate_target:
            args += ["--impersonate", impersonate_target]
    return args, prof


TIKTOK_NET_HINT = ("Your PC cannot reach tiktok.com (connection timed out). Turn on your VPN, then in "
                   "Settings → Network choose 'Custom' and enter the VPN's HTTP port (e.g. http://127.0.0.1:7890).")
TIKTOK_IMP_HINT = ("TikTok needs the 'curl_cffi' package, which is missing. Close TubeVault and run start.bat again.")
TIKTOK_LIST_HINT = ("TikTok refuses to hand the profile's video list to downloaders on this connection. "
                    "Reliable workaround: Edit this channel -> 'TikTok video links' -> copy the collector script, "
                    "open the profile on tiktok.com in Chrome, press F12 -> Console, paste it and press Enter. "
                    "It collects every video link; TubeVault then downloads them oldest first.")
TIKTOK_403_HINT = ("TikTok rate-limited rapid profile requests with HTTP 403. TubeVault now downloads profile videos "
                   "one-by-one with cooldowns. If 403 persists, switch Settings → TikTok 403 Bypass Mode to 'Public Cookie-less' or toggle VPN.")
NET_HINT = ("Connection intercepted by a VPN/proxy or antivirus shield. Check Settings → Network.")


def _popen_flags():
    if IS_WIN:
        return {"creationflags": subprocess.CREATE_NO_WINDOW | subprocess.CREATE_NEW_PROCESS_GROUP}
    return {"start_new_session": True}


# --------------------------------------------------------------------------- jobs & queue

RUNTIME = {}
STATS = {}
BROWSER_LOCK = threading.Lock()          # only one profile is read in a browser at a time (no window pile-up)
QUEUE = collections.deque()
PROCS = {}
JOB_LOCK = threading.RLock()
STATE = {"last_auto": time.time(), "queue_paused": False}


def rt(cid):
    return RUNTIME.setdefault(cid, {
        "status": "idle", "pct": 0, "speed": "", "eta": "", "title": "",
        "index": None, "total": None, "new": 0, "skipped": 0, "errors": 0,
        "started": None, "message": "", "mode": "new"
    })


def channel_folder(ch):
    folder = (ch.get("folder") or ch.get("name") or ch["id"]).strip()
    if os.path.isabs(folder):
        return folder
    folder = re.sub(r'[<>:"/\\|?*]', "_", folder)
    return os.path.join(CFG["settings"]["download_root"], folder)


def channel_url(ch, force_web_url=False):
    url = ch["url"].strip()
    if platform_of(url) == "tiktok":
        if ch.get("tt_secuid") and not force_web_url:
            return "tiktokuser:" + ch["tt_secuid"]
        if url.lower().startswith("tiktokuser:"):
            return url
        return normalize_tiktok_profile_url(url)
    if not url.startswith("http"):
        url = "https://www.youtube.com/" + url.lstrip("/")
    content = ch.get("content", "videos")
    p = urlparse(url)
    is_channel_root = re.match(r"^/(@[^/]+|channel/[^/]+|c/[^/]+|user/[^/]+)/?$", p.path or "")
    if is_channel_root and content in ("videos", "shorts", "streams"):
        url = url.rstrip("/") + "/" + content
    return url


def _regex_from_keywords(raw):
    parts = [re.escape(p.strip()) for p in re.split(r"[,|;]+", raw or "") if p.strip()]
    return "|".join(parts)


def read_archived_ids(cid, prefix="tiktok"):
    archive = os.path.join(ARCHIVE_DIR, f"{cid}.txt")
    ids = set()
    if os.path.isfile(archive):
        try:
            with open(archive, "r", encoding="utf-8", errors="replace") as f:
                for line in f:
                    parts = line.strip().split()
                    if len(parts) >= 2 and parts[0].lower() == prefix:
                        ids.add(parts[1])
        except OSError:
            pass
    try:
        with DB_LOCK:
            with db_conn() as conn:
                rows = conn.execute("SELECT video_id FROM videos WHERE channel_id = ? AND video_id != ''", (cid,)).fetchall()
                for r in rows:
                    if r["video_id"]:
                        ids.add(str(r["video_id"]).strip())
    except Exception:
        pass
    return ids


def profile_cache_path(cid):
    return os.path.join(CACHE_DIR, f"{cid}.json")


def load_profile_cache(cid):
    p = profile_cache_path(cid)
    if not os.path.isfile(p):
        return None
    try:
        with open(p, "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return None


def save_profile_cache(cid, items_oldest_first, full_scan=True):
    p = profile_cache_path(cid)
    payload = {
        "updated_at": time.time(),
        "full_scan": bool(full_scan),
        "total": len(items_oldest_first),
        "items": items_oldest_first,
    }
    try:
        tmp = p + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(payload, f, ensure_ascii=False)
        os.replace(tmp, p)
    except Exception:
        pass
    with CFG_LOCK:
        ch = find_channel(cid)
        if ch:
            ch["known_total"] = len(items_oldest_first)
            ch["last_scanned"] = time.time()
            save_config()


def build_cmd(ch, mode="new", target_url=None, force_web_url=False, no_cookies=False,
              impersonate_target="chrome", tt_api_host="", info_json_path=""):
    s = CFG["settings"]
    platform = platform_of(ch["url"])
    everything = mode == "all"
    is_single_target = bool(target_url or info_json_path)
    folder = channel_folder(ch)
    os.makedirs(folder, exist_ok=True)
    archive = os.path.join(ARCHIVE_DIR, f"{ch['id']}.txt")

    q = ch.get("quality") or "default"
    if q == "default":
        q = s["default_quality"]

    tpl_key = s.get("filename_template", "date_title")
    out_tpl = FILENAME_TEMPLATES.get(tpl_key, FILENAME_TEMPLATES["date_title"])

    max_mb = int(ch.get("max_video_mb") or 0) or int(s.get("default_max_video_mb") or 0)
    min_mb = int(ch.get("min_video_mb") or 0)
    fit_budget = bool(s.get("budget_fit_quality", True))

    retries = str(max(0, int(s.get("retries", 5))))
    frag_conc = str(min(16, max(1, int(s.get("concurrent_fragments", 4)))))
    sleep_req = "4" if platform == "tiktok" else "1"

    target_spec = ["--load-info-json", info_json_path] if info_json_path else [target_url or channel_url(ch, force_web_url=force_web_url)]
    cmd = [
        sys.executable, "-m", "yt_dlp", *target_spec,
        "--newline", "--progress", "--no-colors", "--no-simulate",
        "--ignore-errors", "--no-overwrites", "--continue",
        "--retries", retries, "--fragment-retries", retries,
        "--concurrent-fragments", frag_conc,
        "--download-archive", archive,
        "-o", os.path.join(folder, out_tpl),
        "--progress-template",
        "download:PROG|%(progress._percent_str)s|%(progress._speed_str)s|%(progress._eta_str)s",
        "--print", "before_dl:ITEM|%(playlist_autonumber|)s|%(n_entries|)s|%(title)s",
        "--print", "after_move:DONE|%(id)s|%(upload_date>%Y-%m-%d)s|%(duration)s|%(resolution)s|%(ext)s|%(filepath)s|%(title)s",
        "--sleep-requests", sleep_req,
        "--sleep-interval", str(s.get("sleep_min", 4)),
        "--max-sleep-interval", str(max(int(s.get("sleep_max", 9)), int(s.get("sleep_min", 4)))),
    ]

    ff = ENV["ffmpeg"]
    if q == "audio":
        if ff:
            cmd += ["-f", "ba/b", "-x", "--audio-format", "mp3", "--audio-quality", "0"]
        else:
            cmd += ["-f", "ba[ext=m4a]/ba/b"]
    elif ff:
        if max_mb > 0 and fit_budget:
            res_cap = f"[height<={q}]" if q != "best" else ""
            fmt = (
                f"bv*{res_cap}[filesize<={max_mb}M]+ba/"
                f"bv*{res_cap}[filesize_approx<={max_mb}M]+ba/"
                f"b{res_cap}[filesize<={max_mb}M]/"
                f"bv*[filesize<={max_mb}M]+ba/"
                f"bv*[filesize_approx<={max_mb}M]+ba/"
                f"b[filesize<={max_mb}M]/b"
            )
            cmd += ["-f", fmt, "--merge-output-format", "mp4/mkv"]
        else:
            cmd += ["-f", "bv*+ba/b", "--merge-output-format", "mp4/mkv"]
            if q != "best":
                cmd += ["-S", f"res:{q},ext:mp4:m4a"]
    else:
        if max_mb > 0 and fit_budget:
            res_cap = f"[height<={q}]" if q != "best" else ""
            cmd += ["-f", f"b{res_cap}[filesize<={max_mb}M]/b[filesize<={max_mb}M]/b"]
        else:
            cmd += ["-f", "b" if q == "best" else f"b[height<={q}]/b"]

    if max_mb > 0 and not fit_budget:
        cmd += ["--max-filesize", f"{max_mb}M"]
    if min_mb > 0:
        cmd += ["--min-filesize", f"{min_mb}M"]

    if ff and s.get("embed_metadata"):
        cmd += ["--embed-metadata"]
    if ff and s.get("embed_chapters"):
        cmd += ["--embed-chapters"]
    if ff and s.get("embed_thumbnail") and q != "audio":
        cmd += ["--embed-thumbnail"]
    if s.get("write_thumbnail"):
        cmd += ["--write-thumbnail"] + (["--convert-thumbnails", "jpg"] if ff else [])
    if s.get("write_description"):
        cmd += ["--write-description"]
    if s.get("write_info_json"):
        cmd += ["--write-info-json"]
    if s.get("subtitles"):
        cmd += ["--write-subs", "--write-auto-subs", "--sub-langs", s.get("sub_langs") or "en"]
    sb = s.get("sponsorblock", "off")
    if ff and sb == "mark":
        cmd += ["--sponsorblock-mark", "all"]
    elif ff and sb == "remove":
        cmd += ["--sponsorblock-remove", "sponsor,selfpromo,interaction"]
    if s.get("rate_limit"):
        cmd += ["-r", s["rate_limit"]]

    filters = []
    min_dur_m = float(ch.get("min_duration_min") or 0)
    max_dur_m = float(ch.get("max_duration_min") or 0)
    if min_dur_m > 0:
        filters.append(f"duration >= {int(round(min_dur_m * 60))}")
    if max_dur_m > 0:
        filters.append(f"duration <= {int(round(max_dur_m * 60))}")
    inc_rx = _regex_from_keywords(ch.get("include_keywords"))
    exc_rx = _regex_from_keywords(ch.get("exclude_keywords"))
    if inc_rx:
        filters.append(f"title ~= '(?i)({inc_rx})'")
    if exc_rx:
        filters.append(f"title !~= '(?i)({exc_rx})'")
    if filters:
        cmd += ["--match-filters", " & ".join(filters)]

    if not is_single_target:
        quota_yt = max(0, run_quota(ch, mode))
        order_yt = effective_download_order(ch)
        if everything or order_yt == "oldest_first":
            cmd += ["--playlist-reverse"]
        if not everything:
            days = int(ch.get("date_after_days") or 0)
            if days > 0:
                since = (datetime.now() - timedelta(days=days)).strftime("%Y%m%d")
                filter_flag = "--break-match-filters" if platform == "youtube" else "--match-filters"
                cmd += [filter_flag, f"upload_date>={since}"]
            if quota_yt > 0:
                cmd += ["--max-downloads", str(quota_yt)]
            if platform == "youtube" and s.get("fast_check") and ch.get("full_run_done") \
                    and ch.get("content", "videos") != "all" and order_yt != "oldest_first":
                cmd += ["--break-on-existing"]
    else:
        days = int(ch.get("date_after_days") or 0)
        if days > 0:
            since = (datetime.now() - timedelta(days=days)).strftime("%Y%m%d")
            cmd += ["--match-filters", f"upload_date>={since}"]

    if platform == "youtube":
        cmd += ["--extractor-args", "youtubetab:skip=authcheck"]
    elif platform == "tiktok" and tt_api_host:
        cmd += ["--extractor-args", f"tiktok:api_hostname={tt_api_host}"]

    extra, prof = auth_args(ch, platform, no_cookies=no_cookies, impersonate_target=impersonate_target)
    return cmd + extra, prof, max_mb


def lookup_channel_name(cid):
    ch = find_channel(cid)
    if not ch or not ch.get("auto_name") or platform_of(ch["url"]) != "youtube":
        return
    extra, _ = auth_args(ch)
    try:
        out = subprocess.run([sys.executable, "-m", "yt_dlp", channel_url(ch), "--flat-playlist",
                              "--playlist-items", "1", "--no-warnings", "-J",
                              "--extractor-args", "youtubetab:skip=authcheck"] + extra,
                             capture_output=True, text=True, encoding="utf-8", errors="replace",
                             timeout=90, **_popen_flags())
        info = json.loads(out.stdout) if out.stdout.strip().startswith("{") else {}
    except Exception:
        info = {}
    name = (info.get("channel") or info.get("uploader") or "").strip()
    if not name:
        name = re.sub(r"\s+-\s+(Videos|Shorts|Live)$", "", (info.get("title") or "").strip())
    if not name:
        return
    with CFG_LOCK:
        ch = find_channel(cid)
        if not ch or not ch.get("auto_name"):
            return
        old = ch["name"]
        ch["name"] = name
        ch["auto_name"] = False
        if ch.get("auto_folder"):
            old_dir = channel_folder(ch)
            ch["folder"] = name
            new_dir = channel_folder(ch)
            try:
                if os.path.isdir(old_dir) and not os.listdir(old_dir) and not os.path.exists(new_dir):
                    os.rmdir(old_dir)
            except OSError:
                pass
            ch["auto_folder"] = False
        save_config()
    sync_library(cid)
    log("info", f"Channel name found: {name}", old)


def _load_prof_cookies_dict(prof):
    cookies_dict = {}
    if prof and prof.get("type") == "file" and prof.get("path") and os.path.isfile(prof["path"]):
        try:
            cj = http.cookiejar.MozillaCookieJar()
            cj.load(prof["path"], ignore_discard=True, ignore_expires=True)
            for c in cj:
                if "tiktok.com" in c.domain:
                    cookies_dict[c.name] = c.value
        except Exception:
            pass
    return cookies_dict


def _make_tiktok_cffi_session(imp="chrome", cookies_dict=None):
    from curl_cffi import requests as c_req
    px = resolve_proxy()
    proxies = None if px is None else ({"http": px, "https": px} if px else {})
    sess = c_req.Session(impersonate=imp, proxies=proxies)
    sess.headers.update({
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8",
        "Accept-Language": "en-US,en;q=0.9",
        "Referer": "https://www.tiktok.com/",
    })
    if cookies_dict:
        for k, v in cookies_dict.items():
            sess.cookies.set(k, v, domain=".tiktok.com")
    return sess


def _fetch_tiktok_html(url, prof=None, prefer_cookieless=True):
    px = resolve_proxy()
    proxies = None if px is None else ({"http": px, "https": px} if px else {})
    cookies_dict = _load_prof_cookies_dict(prof) if prof else {}

    attempts = []
    if ENV["impersonate"]:
        if prefer_cookieless:
            attempts.append(("chrome", None))
            attempts.append(("safari", None))
            if cookies_dict:
                attempts.append(("chrome", cookies_dict))
        else:
            if cookies_dict:
                attempts.append(("chrome", cookies_dict))
            attempts.append(("chrome", None))
            attempts.append(("safari", None))

        for imp, cdict in attempts:
            try:
                sess = _make_tiktok_cffi_session(imp=imp, cookies_dict=cdict)
                sess.get("https://www.tiktok.com/", timeout=18, allow_redirects=True)
                r = sess.get(url, timeout=25, allow_redirects=True)
                txt = r.text or ""
                if len(txt) > 1500 and ("__UNIVERSAL_DATA_FOR_REHYDRATION__" in txt or "SIGI_STATE" in txt or "secUid" in txt):
                    return txt, str(r.url), sess
            except Exception:
                continue

    handlers = [] if px is None else [urllib.request.ProxyHandler({"http": px, "https": px} if px else {})]
    opener = urllib.request.build_opener(*handlers)
    req = urllib.request.Request(url, headers={
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/133.0.0.0 Safari/537.36",
        "Accept-Language": "en-US,en;q=0.9",
    })
    if cookies_dict and not prefer_cookieless:
        req.add_header("Cookie", "; ".join(f"{k}={v}" for k, v in cookies_dict.items()))
    with opener.open(req, timeout=20) as resp:
        return resp.read().decode("utf-8", errors="replace"), resp.geturl(), None


def _parse_tiktok_profile_json(html, handle=""):
    """Extracts (secUid, embedded_items_list) from __UNIVERSAL_DATA_FOR_REHYDRATION__ or SIGI_STATE."""
    secuid = ""
    raw_items = []

    m_uni = re.search(r'<script[^>]*id="__UNIVERSAL_DATA_FOR_REHYDRATION__"[^>]*>(.*?)</script>', html, re.S)
    if m_uni:
        try:
            udata = json.loads(m_uni.group(1))
            scope = udata.get("__DEFAULT_SCOPE__", {})
            udetail = scope.get("webapp.user-detail") or {}
            uinfo = udetail.get("userInfo") or {}
            user_obj = uinfo.get("user") or {}
            secuid = (user_obj.get("secUid") or "").strip()
            ilist = udetail.get("itemList") or []
            if isinstance(ilist, list):
                raw_items.extend(ilist)
        except Exception:
            pass

    if not secuid:
        m_sigi = re.search(r'<script[^>]*id="SIGI_STATE"[^>]*>(.*?)</script>', html, re.S)
        if m_sigi:
            try:
                sdata = json.loads(m_sigi.group(1))
                users = (sdata.get("UserModule") or {}).get("users") or {}
                if handle and handle in users:
                    secuid = (users[handle].get("secUid") or "").strip()
                if not secuid:
                    for uobj in users.values():
                        if isinstance(uobj, dict) and uobj.get("secUid"):
                            secuid = str(uobj["secUid"]).strip()
                            break
                imod = sdata.get("ItemModule") or {}
                if isinstance(imod, dict):
                    raw_items.extend(list(imod.values()))
            except Exception:
                pass

    if not secuid:
        sm = SECUID_RE.search(html or "")
        if sm:
            secuid = sm.group(0)

    return secuid, raw_items


def resolve_tt_secuid(ch, force=False):
    if ch.get("tt_secuid") and not force:
        return ch["tt_secuid"]

    _, prof = auth_args(ch, "tiktok")
    video = (ch.get("sample_video") or "").strip()
    clean_prof = normalize_tiktok_profile_url(ch.get("url", ""))
    handle_m = re.search(r"/@([A-Za-z0-9._]+)", clean_prof)
    handle = handle_m.group(1) if handle_m else ""

    if clean_prof.startswith("http"):
        try:
            html, _, _ = _fetch_tiktok_html(clean_prof, prof, prefer_cookieless=True)
            sec, _ = _parse_tiktok_profile_json(html, handle)
            if sec:
                with CFG_LOCK:
                    ch["tt_secuid"] = sec
                    save_config()
                log("success", "TikTok profile ID auto-resolved", ch["name"])
                return sec
            if not video:
                vid_matches = re.findall(r'"id"\s*:\s*"(\d{18,20})"', html)
                if not vid_matches and handle:
                    vid_matches = re.findall(rf"/@{re.escape(handle)}/video/(\d{{15,22}})", html, re.I)
                if vid_matches and handle:
                    video = f"https://www.tiktok.com/@{handle}/video/{vid_matches[0]}"
                    with CFG_LOCK:
                        ch["sample_video"] = video
                        save_config()
        except Exception as e:
            log("debug", f"Profile HTML probe note: {e}", ch["name"])

    if not video:
        return None

    for imp in ("chrome", "safari", None):
        cmd_try = [sys.executable, "-m", "yt_dlp", "--simulate", "--no-warnings",
                   "--print", "channel_id", video]
        ex, _ = auth_args(ch, "tiktok", no_cookies=(imp is None), impersonate_target=imp)
        try:
            out = subprocess.run(cmd_try + ex, capture_output=True, text=True, encoding="utf-8",
                                 errors="replace", timeout=90, **_popen_flags())
            m = SECUID_RE.search(out.stdout or "")
            if m:
                with CFG_LOCK:
                    ch["tt_secuid"] = m.group(0)
                    save_config()
                log("success", "TikTok channel ID resolved ✓", ch["name"])
                return m.group(0)
        except Exception:
            pass
    return None


def enqueue(cid, reason="manual", mode="new", front=False):
    with JOB_LOCK:
        r = rt(cid)
        if r["status"] in ("queued", "running", "stopping"):
            return False
        if front:
            QUEUE.appendleft(cid)
        else:
            QUEUE.append(cid)
        r.update(status="queued", pct=0, title="", speed="", eta="", mode=mode,
                 message="Queued (next up)" if front else "Waiting for a free slot")
    ch = find_channel(cid)
    log("info", f"Queued ({reason})" + (" [priority]" if front else ""), ch["name"] if ch else cid)
    return True


def promote_job(cid):
    with JOB_LOCK:
        if cid in QUEUE:
            QUEUE.remove(cid)
            QUEUE.appendleft(cid)
            rt(cid)["message"] = "Queued (next up)"
            return True
    return False


def stop_job(cid, source=""):
    if source:
        _c = find_channel(cid)
        log("info", f"Stop requested ({source})", _c["name"] if _c else None)
    with JOB_LOCK:
        r = rt(cid)
        if cid in QUEUE:
            QUEUE.remove(cid)
            r.update(status="idle", message="Removed from queue")
            return
        p = PROCS.get(cid)
        if p and p.poll() is None:
            r["status"] = "stopping"
            if IS_WIN:
                subprocess.run(["taskkill", "/PID", str(p.pid), "/T", "/F"], capture_output=True,
                               creationflags=subprocess.CREATE_NO_WINDOW)
            else:
                import signal
                try:
                    os.killpg(os.getpgid(p.pid), signal.SIGTERM)
                except Exception:
                    p.terminate()
        elif r["status"] == "running":
            r.update(status="stopping", message="Stopping…")


def run_post_hook(ch, filepath, title):
    hook = (CFG["settings"].get("post_hook_cmd") or "").strip()
    if not hook:
        return
    env = dict(os.environ, TV_FILE=filepath, TV_TITLE=title, TV_CHANNEL=ch["name"])
    try:
        subprocess.Popen(hook, shell=True, env=env, **_popen_flags())
    except Exception as e:
        log("warning", f"Post-download hook failed: {e}", ch["name"])


def _warm_tiktok_cookie_file(cid):
    """Fetches fresh ttwid / tt_chain_token cookies from tiktok.com via curl_cffi into a temp cookie jar."""
    if not ENV.get("impersonate"):
        return ""
    try:
        from curl_cffi import requests as c_req
        px = resolve_proxy()
        proxies = None if px is None else ({"http": px, "https": px} if px else {})
        sess = c_req.Session(impersonate="chrome", proxies=proxies)
        sess.get("https://www.tiktok.com/", timeout=20, allow_redirects=True)
        jar_path = os.path.join(COOKIE_DIR, f"_warm_{cid}.txt")
        lines = ["# Netscape HTTP Cookie File", "# Auto-warmed by TubeVault", ""]
        exp = int(time.time()) + 86400 * 7
        for k, v in sess.cookies.items():
            if k and v:
                lines.append(f".tiktok.com\tTRUE\t/\tTRUE\t{exp}\t{k}\t{v}")
        if len(lines) > 3:
            with open(jar_path, "w", encoding="utf-8", newline="\n") as f:
                f.write("\n".join(lines) + "\n")
            return jar_path
    except Exception:
        pass
    return ""


def _tiktok_strategies(bypass_mode, vid_id="", handle=""):
    """Returns ordered (label, url_override, no_cookies, impersonate_target, tt_api_host, warm_jar) strategies."""
    desktop_url = f"https://www.tiktok.com/@{handle}/video/{vid_id}" if (vid_id and handle) else ""

    if bypass_mode == "no_cookies":
        return [
            ("Mobile App API (US-East1) + Cookie-less", desktop_url, True, "chrome", "api16-normal-c-useast1a.tiktokv.com", False),
            ("Mobile App API (US-East2) + Safari TLS", desktop_url, True, "safari", "api22-normal-c-useast2a.tiktokv.com", False),
            ("Mobile Core API + Chrome TLS", desktop_url, True, "chrome", "api19-core-c-useast1a.tiktokv.com", False),
            ("Public Cookie-less Web + Chrome TLS", desktop_url, True, "chrome", "", False),
            ("Fresh Session Warmup + Chrome TLS", desktop_url, True, "chrome", "", True),
        ]
    if bypass_mode == "mobile_api":
        return [
            ("Mobile App API (US-East1) + Cookie-less", desktop_url, True, "chrome", "api16-normal-c-useast1a.tiktokv.com", False),
            ("Mobile App API (US-East2) + Safari TLS", desktop_url, True, "safari", "api22-normal-c-useast2a.tiktokv.com", False),
            ("Mobile Core API + Account Cookies", desktop_url, False, "chrome", "api19-core-c-useast1a.tiktokv.com", False),
        ]
    return [
        ("Mobile App API (US-East1) + Cookie-less", desktop_url, True, "chrome", "api16-normal-c-useast1a.tiktokv.com", False),
        ("Mobile App API (US-East2) + Safari TLS", desktop_url, True, "safari", "api22-normal-c-useast2a.tiktokv.com", False),
        ("Public Cookie-less Web + Chrome TLS", desktop_url, True, "chrome", "", False),
        ("Fresh Session Warmup + Chrome TLS", desktop_url, True, "chrome", "", True),
        ("Mobile Core API + Account Cookies", desktop_url, False, "chrome", "api19-core-c-useast1a.tiktokv.com", False),
        ("Account Cookies + Chrome TLS", desktop_url, False, "chrome", "", False),
    ]


def _extract_entries_from_ytdlp_json(data, handle):
    """Normalizes yt-dlp playlist/feed JSON entries into chronological (oldest-first) list."""
    raw_entries = data.get("entries") or []
    videos = []
    seen = set()
    for e in raw_entries:
        if not isinstance(e, dict):
            continue
        vid = str(e.get("id") or "").strip()
        if not vid or vid in seen:
            continue
        seen.add(vid)
        vurl = f"https://www.tiktok.com/@{handle}/video/{vid}" if handle else (e.get("webpage_url") or e.get("url") or "")
        if not vurl:
            continue
        ts = int(e.get("timestamp") or 0)
        videos.append({
            "id": vid,
            "url": vurl,
            "title": (e.get("title") or vid).strip(),
            "timestamp": ts,
            "upload_date": e.get("upload_date") or "",
            "duration": int(e.get("duration") or 0),
            "entry": e,
        })
    videos.reverse()
    if any(v.get("timestamp", 0) > 0 for v in videos):
        videos.sort(key=lambda x: (x.get("timestamp") or 0, int(x["id"]) if x["id"].isdigit() else 0))
    return videos


def _normalize_tiktok_api_item(item, handle):
    """Converts a TikTok web/API itemStruct dict into our internal chronological video dict with direct CDN URLs."""
    if not isinstance(item, dict):
        return None
    vid = str(item.get("id") or "").strip()
    if not vid:
        return None
    author_id = ((item.get("author") or {}).get("uniqueId") or handle or "").strip()
    vurl = f"https://www.tiktok.com/@{author_id}/video/{vid}" if author_id else f"https://www.tiktok.com/video/{vid}"
    ctime = int(item.get("createTime") or 0)
    up_date = datetime.fromtimestamp(ctime).strftime("%Y-%m-%d") if ctime > 0 else ""
    vinfo = item.get("video") or {}
    dur = int(vinfo.get("duration") or 0)
    title = (item.get("desc") or vid).strip()

    cdn_urls = []
    for b in (vinfo.get("bitrateInfo") or []):
        p_addr = b.get("PlayAddr") or {}
        for u in (p_addr.get("UrlList") or []):
            if isinstance(u, str) and u.startswith("http") and u not in cdn_urls:
                cdn_urls.append(u)
    for key in ("playAddr", "downloadAddr"):
        val = vinfo.get(key)
        if isinstance(val, str) and val.startswith("http") and val not in cdn_urls:
            cdn_urls.append(val)
        elif isinstance(val, dict):
            for u in (val.get("UrlList") or []):
                if isinstance(u, str) and u.startswith("http") and u not in cdn_urls:
                    cdn_urls.append(u)

    return {
        "id": vid,
        "url": vurl,
        "title": title,
        "timestamp": ctime,
        "upload_date": up_date,
        "duration": dur,
        "cdn_urls": cdn_urls,
        "width": vinfo.get("width") or "",
        "height": vinfo.get("height") or "",
        "entry": None,
    }


def _enumerate_tiktok_via_cffi_api(ch, clean_prof, handle, quick_top_only=False):
    """
    Native Python TikTok Profile Crawler using curl_cffi TLS impersonation:
    1) Loads profile HTML -> parses __UNIVERSAL_DATA_FOR_REHYDRATION__ / SIGI_STATE for secUid & initial videos.
    2) Paginates https://www.tiktok.com/api/post/item_list/ with secUid + msToken to fetch full profile catalog
       (including direct CDN MP4 stream URLs so downloads work without opening video webpages).
    """
    if not ENV.get("impersonate") or not clean_prof.startswith("http"):
        return [], ""

    _, prof = auth_args(ch, "tiktok")
    try:
        html, _, sess = _fetch_tiktok_html(clean_prof, prof, prefer_cookieless=True)
    except Exception as e:
        return [], f"Profile fetch failed: {e}"

    secuid, embedded_items = _parse_tiktok_profile_json(html, handle)
    if secuid and secuid != ch.get("tt_secuid"):
        with CFG_LOCK:
            ch["tt_secuid"] = secuid
            save_config()

    collected = {}
    for raw_it in embedded_items:
        norm = _normalize_tiktok_api_item(raw_it, handle)
        if norm and norm["id"]:
            collected[norm["id"]] = norm

    if secuid and sess is not None:
        ms_token = sess.cookies.get("msToken", "")
        cursor = "0"
        has_more = True
        pages = 0
        max_pages = 1 if quick_top_only else 25
        while has_more and pages < max_pages:
            pages += 1
            params = {
                "aid": "1988",
                "app_language": "en",
                "app_name": "tiktok_web",
                "browser_language": "en-US",
                "browser_name": "Mozilla",
                "browser_online": "true",
                "browser_platform": "Win32",
                "count": "35",
                "cursor": str(cursor),
                "device_platform": "web_pc",
                "focus_state": "true",
                "from_page": "user",
                "history_len": "2",
                "is_fullscreen": "false",
                "is_page_visible": "true",
                "os": "windows",
                "priority_region": "",
                "referer": "",
                "region": "US",
                "screen_height": "1080",
                "screen_width": "1920",
                "secUid": secuid,
                "tz_name": "America/New_York",
                "webcast_language": "en",
            }
            if ms_token:
                params["msToken"] = ms_token
            try:
                resp = sess.get(
                    "https://www.tiktok.com/api/post/item_list/",
                    params=params,
                    headers={"Accept": "application/json, text/plain, */*", "Referer": clean_prof},
                    timeout=20,
                )
                if resp.status_code != 200 or not resp.text:
                    break
                jdata = resp.json()
                ilist = jdata.get("itemList") or []
                if not ilist:
                    break
                for raw_it in ilist:
                    norm = _normalize_tiktok_api_item(raw_it, handle)
                    if norm and norm["id"]:
                        collected[norm["id"]] = norm
                has_more = bool(jdata.get("hasMore"))
                next_cur = str(jdata.get("cursor") or "")
                if not next_cur or next_cur == cursor:
                    break
                cursor = next_cur
                if has_more and pages < max_pages:
                    time.sleep(0.8)
            except Exception:
                break

    if not collected:
        return [], "TikTok returned empty itemList (profile may require VPN or refreshed cookies)"

    videos = list(collected.values())
    videos.sort(key=lambda x: (x.get("timestamp") or 0, int(x["id"]) if x["id"].isdigit() else 0))
    return videos, ""


def _enumerate_tiktok_profile(ch, strategies, mode="new", force_full_refresh=False):
    """
    Enumerates TikTok profile videos in Oldest -> Newest chronological order:
    1) Native Python curl_cffi profile & /api/post/item_list/ crawler (works even when yt-dlp's @user extractor fails).
    2) yt-dlp via tiktokuser:<secUid> & @handle across Public Cookie-less and Mobile App API hosts.
    3) Uses cached chronological catalog when fresh, doing only a fast top check for newly uploaded posts.
    """
    cid = ch["id"]
    clean_prof = normalize_tiktok_profile_url(ch.get("url", ""))
    handle_m = re.search(r"/@([A-Za-z0-9._]+)", clean_prof)
    handle = handle_m.group(1) if handle_m else ""

    cache_ttl = float(CFG["settings"].get("profile_cache_hours", 6) or 0) * 3600
    cached = None if force_full_refresh else load_profile_cache(cid)
    cache_fresh = bool(cached and cached.get("items") and (cache_ttl <= 0 or (time.time() - cached.get("updated_at", 0)) < cache_ttl))
    quick_top_only = cache_fresh and cached.get("full_scan", False) and mode != "all"

    last_err = ""
    fetched_oldest_first = []

    # Layer 1: Native Python curl_cffi Web API / HTML JSON enumerator
    cffi_vids, cffi_err = _enumerate_tiktok_via_cffi_api(ch, clean_prof, handle, quick_top_only=quick_top_only)
    if cffi_vids:
        fetched_oldest_first = cffi_vids
    elif cffi_err:
        last_err = cffi_err

    # Layer 2: yt-dlp with tiktokuser:<secUid> (bypasses @handle sec_uid bug) and @handle fallback
    if not fetched_oldest_first:
        targets = []
        if ch.get("tt_secuid"):
            targets.append("tiktokuser:" + ch["tt_secuid"])
        if clean_prof.startswith("http") and clean_prof not in targets:
            targets.append(clean_prof)

        scan_modes = [
            ("Public Cookie-less Feed", True, "chrome", ""),
            ("Mobile App API Feed", True, "chrome", "api16-normal-c-useast1a.tiktokv.com"),
            ("Account Cookies Feed", False, "chrome", ""),
        ]

        for target in targets:
            for _, no_cookies, imp_target, tt_host in scan_modes:
                for use_flat in (False, True):
                    cmd = [
                        sys.executable, "-m", "yt_dlp", target,
                        "--ignore-errors", "--no-warnings", "--dump-single-json",
                        "--no-clean-info-json", "--sleep-requests", "1",
                    ]
                    if use_flat:
                        cmd.append("--flat-playlist")
                    if quick_top_only:
                        cmd += ["--playlist-end", "15"]
                    if tt_host:
                        cmd += ["--extractor-args", f"tiktok:api_hostname={tt_host}"]
                    extra, _ = auth_args(ch, "tiktok", no_cookies=no_cookies, impersonate_target=imp_target)
                    try:
                        out = subprocess.run(cmd + extra, capture_output=True, text=True, encoding="utf-8",
                                             errors="replace", timeout=150, **_popen_flags())
                        json_line = ""
                        for ln in reversed((out.stdout or "").splitlines()):
                            ln_s = ln.strip()
                            if ln_s.startswith("{") and ln_s.endswith("}"):
                                json_line = ln_s
                                break
                        if json_line:
                            data = json.loads(json_line)
                            vids = _extract_entries_from_ytdlp_json(data, handle)
                            if vids:
                                fetched_oldest_first = vids
                                break
                        err_lines = [l.strip() for l in (out.stderr or "").splitlines() if "ERROR:" in l]
                        if err_lines:
                            last_err = err_lines[-1]
                    except Exception as e:
                        last_err = str(e)
                if fetched_oldest_first:
                    break
            if fetched_oldest_first:
                break

    if quick_top_only and cached:
        merged = list(cached.get("items") or [])
        by_id = {v["id"]: i for i, v in enumerate(merged) if v.get("id")}
        for nv in fetched_oldest_first:
            vid = nv.get("id")
            if vid in by_id:
                merged[by_id[vid]] = nv
            else:
                merged.append(nv)
        if merged:
            save_profile_cache(cid, merged, full_scan=True)
            return merged, ""

    if fetched_oldest_first:
        save_profile_cache(cid, fetched_oldest_first, full_scan=(not quick_top_only))
        return fetched_oldest_first, ""

    if cached and cached.get("items"):
        return cached["items"], ""

    return [], last_err or "Could not list videos from TikTok profile"


def _write_temp_video_info_json(cid, vid_dict):
    """If the profile feed entry already contains direct CDN formats, write a single-video info.json for --load-info-json."""
    entry = vid_dict.get("entry")
    if not isinstance(entry, dict):
        return ""
    formats = entry.get("formats") or []
    direct_url = entry.get("url") or ""
    has_media = bool(formats) or (
        isinstance(direct_url, str) and direct_url.startswith("http") and "/video/" not in urlparse(direct_url).path
    )
    if not has_media:
        return ""
    payload = dict(entry)
    payload["_type"] = "video"
    payload["extractor"] = "TikTok"
    payload["extractor_key"] = "TikTok"
    payload["webpage_url"] = vid_dict["url"]
    if not payload.get("id") and vid_dict.get("id"):
        payload["id"] = vid_dict["id"]
    p_path = os.path.join(COOKIE_DIR, f"_ttinfo_{cid}_{vid_dict.get('id') or uuid.uuid4().hex[:6]}.json")
    try:
        with open(p_path, "w", encoding="utf-8") as f:
            json.dump(payload, f, ensure_ascii=False)
        return p_path
    except Exception:
        return ""


def _save_cdn_stream_candidates(ch, vid_dict, candidates, sess, up_date, dur, res_str, title, r):
    vid_id = vid_dict.get("id") or ""
    folder = channel_folder(ch)
    os.makedirs(folder, exist_ok=True)
    archive = os.path.join(ARCHIVE_DIR, f"{ch['id']}.txt")
    safe_title = re.sub(r'[<>:"/\\|?*\x00-\x1f]', "_", title or vid_id or "TikTok Video")[:140].strip(" .") or vid_id
    out_name = f"{up_date} - {safe_title} [{vid_id}].mp4" if vid_id else f"{up_date} - {safe_title}.mp4"
    out_path = os.path.join(folder, out_name)

    for media_url in candidates:
        if r["status"] == "stopping":
            return False
        try:
            mresp = sess.get(media_url, headers={"Referer": "https://www.tiktok.com/"}, timeout=60, stream=True)
            if mresp.status_code not in (200, 206):
                continue
            tmp_mp4 = out_path + ".part"
            written = 0
            with open(tmp_mp4, "wb") as wf:
                for chunk in mresp.iter_content(chunk_size=65536):
                    if r["status"] == "stopping":
                        break
                    if chunk:
                        wf.write(chunk)
                        written += len(chunk)
            if written > 10240 and r["status"] != "stopping":
                os.replace(tmp_mp4, out_path)
                if vid_id:
                    with open(archive, "a", encoding="utf-8") as af:
                        af.write(f"tiktok {vid_id}\n")
                fsize = record_video(ch, vid_id, up_date, dur, res_str, "mp4", out_path, title)
                r["new"] += 1
                st_cur = STATS.setdefault(ch["id"], {"files": 0, "bytes": 0, "avg_bytes": 0})
                st_cur["files"] += 1
                st_cur["bytes"] += fsize
                st_cur["avg_bytes"] = int(st_cur["bytes"] / st_cur["files"]) if st_cur["files"] else 0
                size_lbl = f" ({fsize / (1024*1024):.1f} MB)" if fsize else ""
                log("success", f"Saved via Direct Stream{size_lbl}: {title}", ch["name"])
                run_post_hook(ch, out_path, title)
                return True
            elif os.path.exists(tmp_mp4):
                try:
                    os.remove(tmp_mp4)
                except OSError:
                    pass
        except Exception:
            continue
    return False


def _direct_tiktok_curl_fallback(ch, vid_dict, r):
    """Native Python downloader using curl_cffi TLS impersonation + pre-extracted CDN URLs or video webpage JSON."""
    if not ENV.get("impersonate"):
        return False

    vurl = vid_dict["url"]
    vid_id = vid_dict.get("id") or ""
    pre_cdns = vid_dict.get("cdn_urls") or []

    for imp in ("chrome", "safari"):
        if r["status"] == "stopping":
            return False
        try:
            sess = _make_tiktok_cffi_session(imp=imp)
            sess.get("https://www.tiktok.com/", timeout=20, allow_redirects=True)

            if pre_cdns:
                up_date = vid_dict.get("upload_date") or datetime.now().strftime("%Y-%m-%d")
                dur = int(vid_dict.get("duration") or 0)
                w_px = vid_dict.get("width") or ""
                h_px = vid_dict.get("height") or ""
                res_str = f"{w_px}x{h_px}" if (w_px and h_px) else ""
                title = (vid_dict.get("title") or vid_id or "TikTok Video").strip()
                if _save_cdn_stream_candidates(ch, vid_dict, pre_cdns, sess, up_date, dur, res_str, title, r):
                    return True

            resp = sess.get(vurl, headers={"Referer": "https://www.tiktok.com/"}, timeout=25, allow_redirects=True)
            html = resp.text or ""
            item = None
            m_uni = re.search(r'<script[^>]*id="__UNIVERSAL_DATA_FOR_REHYDRATION__"[^>]*>(.*?)</script>', html, re.S)
            if m_uni:
                udata = json.loads(m_uni.group(1))
                scope = udata.get("__DEFAULT_SCOPE__", {})
                detail = scope.get("webapp.video-detail", {})
                item = (detail.get("itemInfo") or {}).get("itemStruct")
            if not item:
                m_sigi = re.search(r'<script[^>]*id="SIGI_STATE"[^>]*>(.*?)</script>', html, re.S)
                if m_sigi:
                    sdata = json.loads(m_sigi.group(1))
                    imod = sdata.get("ItemModule") or {}
                    item = imod.get(vid_id) or (next(iter(imod.values())) if imod else None)
            if not isinstance(item, dict):
                continue

            norm = _normalize_tiktok_api_item(item, "")
            if not norm or not norm.get("cdn_urls"):
                continue
            up_date = norm.get("upload_date") or datetime.now().strftime("%Y-%m-%d")
            res_str = f"{norm['width']}x{norm['height']}" if (norm.get("width") and norm.get("height")) else ""
            if _save_cdn_stream_candidates(ch, vid_dict, norm["cdn_urls"], sess, up_date, norm["duration"], res_str, norm["title"], r):
                return True
        except Exception:
            continue
    return False


def _run_ytdlp_process(cid, ch, cmd, r, quota_halt_holder):
    """Runs a single yt-dlp invocation and parses progress/items/errors."""
    name = ch["name"]
    platform = platform_of(ch["url"])
    env = dict(os.environ, PYTHONIOENCODING="utf-8", PYTHONUTF8="1")
    with JOB_LOCK:
        if r["status"] == "stopping":
            return 0, False, False, False
        try:
            p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL,
                                 text=True, encoding="utf-8", errors="replace", env=env, bufsize=1, **_popen_flags())
        except Exception as e:
            r["errors"] += 1
            log("error", f"Could not start yt-dlp: {e}", name)
            return 1, False, False, False
        PROCS[cid] = p

    bot_warned = net_warned = tt_timeout = False
    saw_403 = False
    saw_secuid_err = False

    for raw in p.stdout:
        line = ANSI_RE.sub("", raw).strip()
        if not line:
            continue
        if line.startswith("PROG|"):
            parts = line.split("|")
            m = re.search(r"([\d.]+)%", parts[1] if len(parts) > 1 else "")
            if m:
                r["pct"] = float(m.group(1))
            r["speed"] = (parts[2] if len(parts) > 2 else "").strip().replace("Unknown B/s", "")
            r["eta"] = (parts[3] if len(parts) > 3 else "").strip().replace("Unknown", "")
            r["message"] = ""
        elif line.startswith("ITEM|"):
            _, idx, tot, title = (line.split("|", 3) + ["", "", "", ""])[:4]
            r.update(title=title, pct=0, message="")
            if idx.isdigit():
                r["index"] = int(idx)
            if tot.isdigit():
                r["total"] = int(tot)
            log("info", f"Downloading: {title}", name)
        elif line.startswith("DONE|"):
            parts = line.split("|", 7)
            if len(parts) >= 8:
                _, vid_id, up_date, dur, res_str, ext_str, fpath, title = parts
            else:
                vid_id = up_date = dur = res_str = ext_str = fpath = ""
                title = line[5:]
            fsize = record_video(ch, vid_id, up_date, dur, res_str, ext_str, fpath, title)
            r["new"] += 1
            st_cur = STATS.setdefault(cid, {"files": 0, "bytes": 0, "avg_bytes": 0})
            st_cur["files"] += 1
            st_cur["bytes"] += fsize
            st_cur["avg_bytes"] = int(st_cur["bytes"] / st_cur["files"]) if st_cur["files"] else 0
            size_lbl = f" ({fsize / (1024*1024):.1f} MB)" if fsize else ""
            log("success", f"Saved{size_lbl}: {title}", name)
            if fpath:
                run_post_hook(ch, fpath, title)
            ok_after, reason_after = check_storage_guards(ch)
            if not ok_after:
                quota_halt_holder[0] = reason_after
                log("warning", f"Halting channel: {reason_after}", name)
                stop_job(cid, "storage guard")
        elif "File is larger than max-filesize" in line or "File is smaller than min-filesize" in line or "does not pass filter" in line:
            r["skipped"] += 1
            log("info", f"Skipped (filter/size limit): {line}", name)
        elif line.startswith("ERROR:"):
            msg = line[6:].strip()
            if platform == "tiktok" and ("secondary user" in msg or "sec_uid" in msg):
                saw_secuid_err = True
            if platform == "tiktok" and ("403" in msg or "Forbidden" in msg):
                saw_403 = True
            r["errors"] += 1
            if ("SSL" in msg or "WRONG_VERSION_NUMBER" in msg or "ProxyError" in msg) and not net_warned:
                log("error", NET_HINT, name)
                net_warned = True
            if platform == "youtube" and ("Sign in to confirm" in msg or "not a bot" in msg) and not bot_warned:
                log("error", "YouTube wants a signed-in session. Refresh account cookies on the Accounts page.", name)
                bot_warned = True
            log("error", msg, name)
        elif line.startswith("WARNING:"):
            msg = line[8:].strip()
            if "JavaScript runtime" in msg:
                msg += " → Install Deno (run install_extras.bat)."
            if platform == "tiktok" and ("403" in msg or "Forbidden" in msg):
                saw_403 = True
            if platform == "tiktok" and re.search(r"timed out|Max retries|Connection (reset|aborted|refused)|ConnectionPool", msg, re.I):
                tt_timeout = True
            if platform == "tiktok" and "impersonat" in msg.lower() and not ENV["impersonate"]:
                log("error", TIKTOK_IMP_HINT, name)
            if ("WRONG_VERSION_NUMBER" in msg or "ProxyError" in msg) and not net_warned:
                log("error", NET_HINT, name)
                net_warned = True
            log("warning", msg, name)
        else:
            log("debug", line, name)

    rc = p.wait()
    PROCS.pop(cid, None)
    return rc, saw_403, saw_secuid_err, tt_timeout


def effective_videos_per_run(ch, mode="new"):
    """Returns per-run video quota (0 = unlimited/all)."""
    if mode == "all":
        return 0
    ch_quota = int(ch.get("videos_per_run") or 0)
    if ch_quota < 0:                      # -1 = "everything that is left", ignores the dashboard quota
        return 0
    if ch_quota > 0:
        return ch_quota
    ch_legacy = int(ch.get("max_videos") or 0)
    if ch_legacy > 0:
        return ch_legacy
    return max(0, int(CFG["settings"].get("default_videos_per_run") or 0))


def today_key():
    return datetime.now().strftime("%Y-%m-%d")


def downloaded_today(ch):
    d = ch.get("day_log") or {}
    return int(d.get("count") or 0) if d.get("date") == today_key() else 0


def bump_today(ch, n):
    if not ch or n <= 0:
        return
    with CFG_LOCK:
        d = ch.get("day_log") or {}
        if d.get("date") != today_key():
            d = {"date": today_key(), "count": 0}
        d["count"] = int(d.get("count") or 0) + int(n)
        ch["day_log"] = d
        save_config()


def run_quota(ch, mode="new"):
    """Videos this run may download. 0 = all remaining, -1 = today's daily limit is already used up."""
    base = effective_videos_per_run(ch, mode)
    if mode != "new":
        return base
    cap = int(CFG["settings"].get("daily_limit") or 0)
    if cap <= 0:
        return base
    left = cap - downloaded_today(ch)
    if left <= 0:
        return -1
    return left if base == 0 else min(base, left)



def effective_download_order(ch):
    order = (ch.get("download_order") or "default").strip()
    if order in ("oldest_first", "newest_first"):
        return order
    return CFG["settings"].get("default_download_order", "oldest_first")


def run_job(cid):
    ch = find_channel(cid)
    if not ch:
        return
    r = rt(cid)
    mode = r.get("mode", "new")
    counted = [0]

    def sync_today():                       # count finished videos towards today's daily limit
        d = r["new"] - counted[0]
        if d > 0:
            bump_today(find_channel(cid), d)
            counted[0] = r["new"]

    if mode == "new" and run_quota(ch, "new") == -1:
        cap = int(CFG["settings"].get("daily_limit") or 0)
        msg = f"Today's limit reached ({downloaded_today(ch)}/{cap}) · next videos tomorrow"
        r.update(status="done", message=msg, pct=100)
        log("info", msg, ch["name"])
        return

    if mode != "scan":
        ok_guard, guard_reason = check_storage_guards(ch)
        if not ok_guard:
            r.update(status="warning", message=guard_reason)
            log("warning", f"Skipped run: {guard_reason}", ch["name"])
            return

    if ch.get("auto_name"):
        r.update(status="running", message="Looking up channel name…")
        lookup_channel_name(cid)
        ch = find_channel(cid) or ch
    if r["status"] == "stopping":
        r.update(status="idle", message="Stopped by user")
        return

    name = ch["name"]
    platform = platform_of(ch["url"])
    s = CFG["settings"]
    bypass_mode = s.get("tiktok_bypass_mode", "auto")
    strategies = _tiktok_strategies(bypass_mode) if platform == "tiktok" else [("Standard", "", False, None, "", False)]

    quota_halt = [""]
    rc = 0
    tt_timeout = False

    if platform == "tiktok":
        fixed_u = normalize_tiktok_profile_url(ch["url"])
        if fixed_u and fixed_u != ch["url"]:
            with CFG_LOCK:
                ch["url"] = fixed_u
                save_config()
        handle_m = re.search(r"/@([A-Za-z0-9._]+)", fixed_u or ch["url"])
        handle = handle_m.group(1) if handle_m else ""

        if s.get("tt_browser_discovery", True):
            import importlib, importlib.util
            importlib.invalidate_caches()
            if importlib.util.find_spec("playwright") is None:
                log("info", "Automatic new-video discovery needs the 'playwright' package: close TubeVault and run start.bat once.", name)
            else:
                r.update(status="running", message="Waiting for the browser (another profile is being read)…")
                have = read_links(cid)
                got = {}
                locked = False
                while not locked and r["status"] != "stopping":
                    locked = BROWSER_LOCK.acquire(timeout=1)
                try:
                    if locked:
                        r.update(status="running", message="Reading the TikTok profile in Chrome/Edge…")
                        got = browser_collect(ch, quick=bool(have) and mode != "all", known=set(have),
                                              stop_check=lambda: r["status"] == "stopping")
                    if got:
                        added, total = add_links(ch, "\n".join(got.values()))
                        log("success", f"Browser read the profile: {len(got)} videos seen, {added} new → list now {total}", name)
                    else:
                        log("warning", "Browser could not read the profile (blocked or captcha). Using the saved link list.", name)
                except Exception as e:
                    log("warning", f"Browser discovery failed: {e}", name)
                finally:
                    if locked:
                        BROWSER_LOCK.release()
        if r["status"] == "stopping":
            r.update(status="idle", message="Stopped by user")
            return
        list_mode = bool(ch.get("tt_links_count"))
        if not ch.get("tt_secuid") and not list_mode:
            r.update(status="running", message="Resolving TikTok profile ID…")
            resolve_tt_secuid(ch)

        if r["status"] == "stopping":
            r.update(status="idle", message="Stopped by user")
            return

        quota_n = max(0, run_quota(ch, mode))
        order_pref = effective_download_order(ch)
        quota_lbl = f"quota {quota_n} video(s)" if quota_n > 0 else "all remaining"
        order_lbl = "oldest→newest" if order_pref == "oldest_first" else "newest→oldest"

        r.update(status="running", pct=0, new=0, skipped=0, errors=0, started=time.time(), title="",
                 index=None, total=None, message=f"Scanning TikTok profile ({order_lbl}, {quota_lbl})…")
        log("info", f"Started (TikTok · {order_lbl} · {quota_lbl}) → {channel_folder(ch)}", name)

        if list_mode:
            by_id = {v["id"]: v for v in videos_from_link_list(ch)}
            log("info", f"Using your saved video-link list ({len(by_id)} videos) instead of the profile page", name)
            if ch.get("tt_profile_ok"):          # profile listing worked before -> also pick up anything newer
                try:
                    pv, _ = _enumerate_tiktok_profile(ch, strategies, mode=mode, force_full_refresh=(mode == "scan"))
                    fresh = [v for v in pv if v["id"] not in by_id]
                    for v in pv:
                        by_id[v["id"]] = v
                    if fresh:
                        add_links(ch, "\n".join(v["url"] for v in fresh))
                        log("info", f"{len(fresh)} newer video(s) found on the profile and added to the list", name)
                except Exception as e:
                    log("debug", f"Profile top-check skipped: {e}", name)
            videos_oldest_first = sorted(by_id.values(), key=lambda v: (v.get("timestamp") or 0, int(v["id"]) if v["id"].isdigit() else 0))
            enum_err = ""
        else:
            videos_oldest_first, enum_err = _enumerate_tiktok_profile(
                ch, strategies, mode=mode, force_full_refresh=(mode == "scan")
            )
            if videos_oldest_first and not ch.get("tt_profile_ok"):
                with CFG_LOCK:
                    ch["tt_profile_ok"] = True
                    save_config()
        if not videos_oldest_first:
            r["errors"] += 1
            log("error", enum_err or "Could not fetch video list from TikTok profile", name)
            log("error", TIKTOK_LIST_HINT, name)
            rc = 1
        else:
            archived = read_archived_ids(cid, "tiktok")
            ordered_list = list(videos_oldest_first) if order_pref == "oldest_first" else list(reversed(videos_oldest_first))
            pending_all = [v for v in ordered_list if not v["id"] or v["id"] not in archived]
            ids_int = [int(v["id"]) for v in videos_oldest_first if str(v["id"]).isdigit()]
            if ids_int and not ch.get("baseline_id"):
                with CFG_LOCK:                                  # everything up to here is "old backlog"
                    ch["baseline_id"] = max(ids_int)
                    save_config()
            base_id = int(ch.get("baseline_id") or 0)
            if order_pref == "oldest_first" and base_id:
                fresh = sorted((v for v in pending_all if str(v["id"]).isdigit() and int(v["id"]) > base_id),
                               key=lambda v: int(v["id"]), reverse=True)
                if fresh:                                       # new uploads first (newest first), then the old backlog
                    fresh_ids = {v["id"] for v in fresh}
                    pending_all = fresh + [v for v in pending_all if v["id"] not in fresh_ids]
                    log("info", f"{len(fresh)} NEW upload(s) on the profile - they go first", name)
            total_profile = len(videos_oldest_first)
            already_done = total_profile - len(pending_all)

            if mode == "scan":
                log("success", f"Profile count updated: {already_done} downloaded · {len(pending_all)} remaining · {total_profile} total", name)
                r.update(status="done", message=f"{already_done} downloaded · {len(pending_all)} remaining ({total_profile} total)", pct=100)
                with CFG_LOCK:
                    ch = find_channel(cid)
                    if ch:
                        ch["known_total"] = total_profile
                        ch["last_scanned"] = time.time()
                        save_config()
                sync_library(cid)
                return

            batch = pending_all[:quota_n] if quota_n > 0 else pending_all
            log("info", f"Catalog: {total_profile} total · {already_done} downloaded · {len(pending_all)} remaining → running {len(batch)} ({order_lbl})", name)
            r["total"] = len(batch)

            active_strat_idx = 0
            for idx_v, vid in enumerate(batch, start=1):
                sync_today()
                if r["status"] == "stopping" or quota_halt[0]:
                    break
                r["index"] = idx_v
                r["title"] = vid["title"]
                r["pct"] = 0
                downloaded_ok = False

                if vid.get("cdn_urls"):
                    r["message"] = "Downloading directly from TikTok CDN stream…"
                    if _direct_tiktok_curl_fallback(ch, vid, r):
                        downloaded_ok = True

                info_json_file = "" if downloaded_ok else _write_temp_video_info_json(cid, vid)
                if info_json_file:
                    r["message"] = "Downloading directly from feed CDN stream (0 webpage requests)…"
                    err_before = r["errors"]
                    new_before = r["new"]
                    skip_before = r["skipped"]
                    cmd_json, _, _ = build_cmd(ch, mode, info_json_path=info_json_file, no_cookies=True, impersonate_target="chrome")
                    _, _, _, t_out = _run_ytdlp_process(cid, ch, cmd_json, r, quota_halt)
                    tt_timeout = tt_timeout or t_out
                    try:
                        os.remove(info_json_file)
                    except OSError:
                        pass
                    if r["new"] > new_before or r["skipped"] > skip_before:
                        r["errors"] = err_before
                        downloaded_ok = True
                    else:
                        r["errors"] = err_before

                if not downloaded_ok and r["status"] != "stopping" and not quota_halt[0]:
                    vid_strats = _tiktok_strategies(bypass_mode, vid_id=vid["id"], handle=handle)
                    if not vid_strats:
                        vid_strats = [("Direct Video URL", vid["url"], True, "chrome", "", False)]

                    for attempt in range(len(vid_strats)):
                        if r["status"] == "stopping" or quota_halt[0]:
                            break
                        s_idx = (active_strat_idx + attempt) % len(vid_strats)
                        strat_label, target_vurl, no_cookies, imp_target, tt_host, use_warm = vid_strats[s_idx]
                        warm_path = _warm_tiktok_cookie_file(cid) if use_warm else ""

                        cmd, _, _ = build_cmd(
                            ch, mode, target_url=target_vurl or vid["url"],
                            no_cookies=(no_cookies or bool(warm_path)),
                            impersonate_target=imp_target, tt_api_host=tt_host
                        )
                        if warm_path:
                            cmd += ["--cookies", warm_path]

                        err_before = r["errors"]
                        new_before = r["new"]
                        skip_before = r["skipped"]
                        _, _, _, t_out = _run_ytdlp_process(cid, ch, cmd, r, quota_halt)
                        tt_timeout = tt_timeout or t_out

                        if warm_path and os.path.exists(warm_path):
                            try:
                                os.remove(warm_path)
                            except OSError:
                                pass

                        if r["new"] > new_before or r["skipped"] > skip_before:
                            r["errors"] = err_before
                            active_strat_idx = s_idx
                            downloaded_ok = True
                            break

                        r["errors"] = err_before
                        if attempt + 1 < len(vid_strats):
                            next_label = vid_strats[(s_idx + 1) % len(vid_strats)][0]
                            r["message"] = f"Switching to {next_label}…"
                            log("warning", f"Video {idx_v}/{len(batch)} retrying via {next_label}…", name)
                            for _ in range(3):
                                if r["status"] == "stopping":
                                    break
                                time.sleep(1)

                if not downloaded_ok and r["status"] != "stopping" and not quota_halt[0]:
                    r["message"] = "Trying direct Python TLS stream extractor…"
                    log("info", f"Trying direct Python TLS extractor for video {idx_v}/{len(batch)}…", name)
                    if _direct_tiktok_curl_fallback(ch, vid, r):
                        downloaded_ok = True
                    else:
                        r["errors"] += 1
                        log("error", f"All TikTok strategies failed for {vid['url']}", name)

                if idx_v < len(batch) and r["status"] != "stopping" and not quota_halt[0]:
                    s_min = max(2, int(s.get("sleep_min", 4)))
                    s_max = max(s_min, int(s.get("sleep_max", 9)))
                    pause_sec = random.randint(s_min, s_max)
                    r["message"] = f"Waiting {pause_sec}s before next video ({idx_v}/{len(batch)})…"
                    for _ in range(pause_sec):
                        if r["status"] == "stopping":
                            break
                        time.sleep(1)
            rc = 0
    else:
        # YouTube path
        try:
            cmd, prof, max_mb = build_cmd(ch, mode)
        except Exception as e:
            r.update(status="error", message=f"Could not prepare job: {e}")
            log("error", f"Could not prepare job: {e}", name)
            return

        budget_note = f" · max {max_mb} MB/video" if max_mb > 0 else ""
        acc_note = f" · account: {prof['name']}" if prof else ""
        r.update(status="running", pct=0, new=0, skipped=0, errors=0, started=time.time(), title="",
                 index=None, total=None,
                 message=("Scanning full channel…" if mode == "all" else "Scanning channel…") + budget_note)
        log("info", f"Started (YouTube, {'ALL oldest→newest' if mode == 'all' else 'new'}"
                    f"{budget_note}{acc_note}) → {channel_folder(ch)}", name)

        if prof and prof["type"] == "file" and platform not in profile_platforms(prof):
            log("warning", f"Selected account '{prof['name']}' has no signed-in YouTube session cookies.", name)
        if mode == "all":
            with CFG_LOCK:
                ch["full_run_done"] = False
                save_config()

        rc, _, _, _ = _run_ytdlp_process(cid, ch, cmd, r, quota_halt)

    if platform == "tiktok" and r["new"] == 0 and r["errors"] > 0 and tt_timeout:
        log("error", TIKTOK_NET_HINT, name)

    sync_today()
    stopped = r["status"] == "stopping"
    ok = rc in (0, 101)
    skip_txt = f" · {r['skipped']} skipped" if r["skipped"] else ""
    if quota_halt[0]:
        result, status = f"{quota_halt[0]} · {r['new']} new", "warning"
    elif stopped:
        result, status = "Stopped by user", "idle"
    elif ok and r["errors"] == 0:
        result = (f"Everything downloaded · {r['new']} new{skip_txt}" if mode == "all"
                  else f"Up to date · {r['new']} new{skip_txt}")
        status = "done"
    elif ok or r["new"] > 0:
        result, status = f"{r['new']} new{skip_txt} · {r['errors']} error(s)", "warning"
    else:
        result, status = f"Failed (code {rc}) · see Activity", "error"

    r.update(status=status, message=result, pct=100 if status == "done" else r["pct"], speed="", eta="")
    with CFG_LOCK:
        ch = find_channel(cid)
        if ch:
            ch["last_run"] = time.time()
            ch["last_result"] = result
            ch["last_status"] = status
            ch["last_new"] = r["new"]
            ch["last_mode"] = mode
            if ok and not stopped and not quota_halt[0] and r["errors"] == 0 and (
                    mode == "all" or (not ch.get("date_after_days") and not ch.get("max_videos"))):
                ch["full_run_done"] = True
            save_config()
    log("success" if status == "done" else ("info" if stopped else "warning" if status == "warning" else "error"),
        f"Finished: {result}", name)
    sync_library(cid)


def scheduler():
    while True:
        try:
            with JOB_LOCK:
                if not STATE["queue_paused"]:
                    running = sum(1 for c, p in PROCS.items() if p.poll() is None) + \
                              sum(1 for c, r in RUNTIME.items() if r["status"] in ("running", "stopping") and c not in PROCS)
                    limit = max(1, int(CFG["settings"].get("max_parallel", 2)))
                    while QUEUE and running < limit:
                        cid = QUEUE.popleft()
                        rt(cid)["status"] = "running"
                        threading.Thread(target=run_job, args=(cid,), daemon=True).start()
                        running += 1
            hours = float(CFG["settings"].get("auto_check_hours") or 0)
            if hours > 0 and time.time() - STATE["last_auto"] >= hours * 3600:
                if within_schedule_window():
                    STATE["last_auto"] = time.time()
                    log("info", "Automatic check started for all enabled channels")
                    ordered = sorted(CFG["channels"], key=lambda x: int(x.get("priority") or 0), reverse=True)
                    for ch in ordered:
                        if ch.get("enabled", True):
                            enqueue(ch["id"], "auto-check")
        except Exception as e:
            log("error", f"Scheduler error: {e}")
        time.sleep(1)


# --------------------------------------------------------------------------- cookies

def normalize_cookies(content):
    text = (content or "").strip().lstrip("\ufeff")
    if text.startswith("[") or text.startswith("{"):
        try:
            data = json.loads(text)
        except json.JSONDecodeError as e:
            raise ValueError(f"Invalid JSON cookie file ({e.msg}, line {e.lineno}).")
        if isinstance(data, dict):
            data = data.get("cookies") or data.get("Cookies") or []
        lines = ["# Netscape HTTP Cookie File", "# Converted from JSON by TubeVault", ""]
        for c in data if isinstance(data, list) else []:
            if not isinstance(c, dict) or not c.get("name") or not (c.get("domain") or c.get("host")):
                continue
            domain = str(c.get("domain") or c.get("host"))
            host_only = c.get("hostOnly", not domain.startswith("."))
            if not host_only and not domain.startswith("."):
                domain = "." + domain
            exp = c.get("expirationDate", c.get("expires", c.get("expiry", 0)))
            try:
                exp = int(float(exp)) if exp and not c.get("session") and float(exp) > 0 else 0
            except (TypeError, ValueError):
                exp = 0
            prefix = "#HttpOnly_" if c.get("httpOnly") else ""
            value = str(c.get("value", "")).replace("\t", " ").replace("\r", "").replace("\n", "")
            lines.append("\t".join([prefix + domain, "FALSE" if host_only else "TRUE", c.get("path") or "/",
                                    "TRUE" if c.get("secure") else "FALSE", str(exp), str(c["name"]), value]))
        if len(lines) <= 3:
            raise ValueError("No cookies found in the JSON file.")
        return "\n".join(lines) + "\n"
    if "\t" not in text:
        raise ValueError("Unrecognised cookie format. Use Netscape cookies.txt or JSON export.")
    return text + "\n" if text.startswith("# Netscape") else "# Netscape HTTP Cookie File\n" + text + "\n"


def inspect_cookie_file(path):
    try:
        with open(path, "r", encoding="utf-8", errors="replace") as f:
            text = f.read()
    except OSError as e:
        return {"ok": False, "platforms": {}, "detail": str(e)}
    rows = [l.split("\t") for l in text.splitlines() if l.strip() and (not l.startswith("#") or l.startswith("#HttpOnly_"))]
    rows = [r for r in rows if len(r) >= 7]
    if not rows:
        return {"ok": False, "platforms": {}, "detail": "Not a Netscape cookies.txt file (no cookie rows found)."}
    found, notes = {}, []
    for key, pf in PLATFORMS.items():
        mine = []
        for r in rows:
            dom = r[0].lower().removeprefix("#httponly_").lstrip(".")
            if any(dom == d or dom.endswith("." + d) for d in pf["domains"]):
                mine.append(r)
        if not mine:
            continue
        names = {r[5] for r in mine}
        logged_in = bool(names & pf["login"])
        expiry = [int(r[4]) for r in mine if r[5] in pf["auth"] and r[4].isdigit() and int(r[4]) > 0]
        found[key] = {"count": len(mine), "logged_in": logged_in, "soonest_expiry": min(expiry) if expiry else None}
        notes.append(f"{pf['label']}: " + ("signed in" if logged_in else "cookies found, not signed in"))
    if not found:
        return {"ok": False, "platforms": {}, "detail": "No YouTube or TikTok cookies found in this file."}
    return {"ok": any(v["logged_in"] for v in found.values()), "platforms": found, "detail": " · ".join(notes)}


# --------------------------------------------------------------------------- HTTP & media streaming

def public_state(since):
    with LOG_LOCK:
        logs = [l for l in LOG if l["id"] > since]
    chans = []
    for c in CFG["channels"]:
        d = dict(c)
        pf = platform_of(c["url"])
        prof = pick_profile(c, pf)
        st_c = STATS.get(c["id"], {"files": 0, "bytes": 0, "avg_bytes": 0})
        d["runtime"] = rt(c["id"])
        d["stats"] = st_c
        known_tot = int(c.get("known_total") or 0)
        dl_cnt = int(st_c.get("files") or 0)
        d["known_total"] = max(known_tot, dl_cnt)
        d["remaining"] = max(0, d["known_total"] - dl_cnt) if d["known_total"] > 0 else None
        d["effective_quota"] = effective_videos_per_run(c, "new")
        d["today_count"] = downloaded_today(c)
        d["daily_limit"] = int(CFG["settings"].get("daily_limit") or 0)
        d["effective_order"] = effective_download_order(c)
        d["resolved_folder"] = channel_folder(c)
        d["resolved_url"] = channel_url(c)
        d["resolved_account"] = prof["name"] if prof else ""
        d["platform"] = pf
        chans.append(d)
    profiles = []
    for p in CFG["cookie_profiles"]:
        d = {k: v for k, v in p.items()}
        if p["type"] == "file":
            d["check"] = inspect_cookie_file(p["path"])
        profiles.append(d)
    return {
        "app": APP_NAME,
        "version": APP_VERSION,
        "settings": CFG["settings"],
        "channels": chans,
        "cookie_profiles": profiles,
        "env": ENV,
        "disk": disk_info(),
        "library": library_summary(),
        "quality_rates": QUALITY_MB_PER_MIN,
        "queue": list(QUEUE),
        "queue_paused": STATE["queue_paused"],
        "logs": logs,
        "last_log_id": _log_id,
        "next_auto": (STATE["last_auto"] + float(CFG["settings"].get("auto_check_hours") or 0) * 3600)
        if float(CFG["settings"].get("auto_check_hours") or 0) > 0 else None,
    }


def open_path(path):
    os.makedirs(path, exist_ok=True)
    if IS_WIN:
        os.startfile(path)  # noqa
    elif sys.platform == "darwin":
        subprocess.Popen(["open", path])
    else:
        subprocess.Popen(["xdg-open", path])


def browse_folder(initial):
    start_dir = initial if initial and os.path.isdir(initial) else os.path.expanduser("~")
    code = ("import tkinter as tk, tkinter.filedialog as fd, sys;r=tk.Tk();r.withdraw();"
            "r.attributes('-topmost',True);print(fd.askdirectory(initialdir=sys.argv[1]) or '')")
    out = subprocess.run([sys.executable, "-c", code, start_dir],
                         capture_output=True, text=True, timeout=600)
    if out.returncode != 0:
        raise RuntimeError((out.stderr or "Folder picker is unavailable in this Python install.").strip().splitlines()[-1])
    return os.path.normpath(out.stdout.strip()) if out.stdout.strip() else ""


CHANNEL_FIELDS = (
    "name", "url", "folder", "content", "quality", "cookie_profile",
    "date_after_days", "max_videos", "videos_per_run", "download_order",
    "enabled", "sample_video",
    "max_video_mb", "min_video_mb", "max_channel_gb",
    "min_duration_min", "max_duration_min",
    "include_keywords", "exclude_keywords", "priority"
)


def _resolve_short_tiktok_url(short_url):
    px = resolve_proxy()
    handlers = [] if px is None else [urllib.request.ProxyHandler({"http": px, "https": px} if px else {})]
    opener = urllib.request.build_opener(*handlers)
    req = urllib.request.Request(short_url, headers={"User-Agent": "Mozilla/5.0"})
    try:
        with opener.open(req, timeout=15) as resp:
            return resp.geturl()
    except Exception:
        return short_url


def tt_fix_input(data):
    u = (data.get("url") or "").strip()
    if TT_SHORT_RE.match(u):
        u = _resolve_short_tiktok_url(u)
        data["url"] = u
    if platform_of(u) == "tiktok":
        mv = TT_VIDEO_RE.match(re.split(r"[?#]", u, maxsplit=1)[0])
        if mv:
            data["sample_video"] = re.split(r"[?#]", u, maxsplit=1)[0]
        data["url"] = normalize_tiktok_profile_url(u)
    sv = (data.get("sample_video") or "").strip()
    if sv:
        sv_clean = re.split(r"[?#]", sv, maxsplit=1)[0]
        if not TT_VIDEO_RE.match(sv_clean):
            raise ValueError("The TikTok video link must look like https://www.tiktok.com/@name/video/1234567890")
        data["sample_video"] = sv_clean
    return data


def create_channel(data):
    """Creates and saves a channel from request data (shared by the Add dialog and the TikTok collector)."""
    ch = {
        "id": uuid.uuid4().hex[:10], "created": time.time(), "enabled": True,
        "content": "videos", "quality": "default", "cookie_profile": "default",
        "date_after_days": 0, "max_videos": 0,
        "max_video_mb": 0, "min_video_mb": 0, "max_channel_gb": 0,
        "min_duration_min": 0, "max_duration_min": 0,
        "include_keywords": "", "exclude_keywords": "", "priority": 0,
    }
    for k in CHANNEL_FIELDS:
        if k in data:
            ch[k] = data[k]
    tiktok = platform_of(ch["url"]) == "tiktok"
    if not ch.get("name"):
        mm = re.search(r"/(@[^/?]+)", ch["url"])
        ch["name"] = mm.group(1) if mm else ("TikTok " if tiktok else "New channel ") + ch["id"][:4]
        ch["auto_name"] = not mm and not tiktok
    if not ch.get("folder"):
        ch["folder"] = ch["name"].lstrip("@") + (" (TikTok)" if tiktok else "")
        ch["auto_folder"] = not tiktok
    with CFG_LOCK:
        CFG["channels"].append(ch)
        save_config()
    log("info", f"Channel added: {ch['url']}", ch["name"])
    sync_library(ch["id"])
    return ch


def collect_links(text):
    """Receives video links sent by the browser collector script; routes them to (or creates) the channel."""
    groups = {}
    for m in TT_LINK_RE.finditer(text or ""):
        groups.setdefault(m.group(1).lower(), (m.group(1), []))[1].append(m.group(0))
    result = []
    for key, (handle, urls) in groups.items():
        ch = next((c for c in CFG["channels"]
                   if platform_of(c["url"]) == "tiktok" and tt_handle_of(c["url"]).lower() == key), None)
        created = False
        if not ch:
            ch = create_channel({"url": f"https://www.tiktok.com/@{handle}"})
            created = True
        added, total = add_links(ch, "\n".join(urls))
        log("success", f"Collector: {added} new link(s) saved ({total} total)" + (" - channel created" if created else ""), ch["name"])
        result.append({"channel": ch["name"], "added": added, "total": total, "created": created})
    return {"ok": True, "channels": result}


YT_URL_RE = re.compile(r"^(?:https?://)?(?:www\.|m\.)?(?:youtube\.com|youtu\.be)/\S+$", re.I)
TT_BARE_RE = re.compile(r"^@([A-Za-z0-9._]{2,40})$")


def parse_profile_inputs(text):
    """Pulls profiles out of any pasted text (one per line, commas, spaces, messy lists all work).
    Returns (profiles, invalid); profiles = [{"url", "platform", "videos": [video links]}], de-duplicated."""
    profiles, seen, invalid = [], {}, []
    text = re.sub(r"(?<=\S)(?=https?://)", " ", text or "")           # glued links: ...abchttps://... -> two links
    for tok in re.split(r"[\s,;]+", text):
        tok = tok.strip().strip("\"'()<>[]")
        if not tok:
            continue
        url, video = "", ""
        if TT_SHORT_RE.match(tok):
            tok = _resolve_short_tiktok_url(tok)
        clean = re.split(r"[?#]", tok, maxsplit=1)[0].rstrip("/")
        if "tiktok.com" in clean.lower() or TT_BARE_RE.match(clean):
            mv = TT_VIDEO_RE.match(clean)
            if mv:
                video = clean
            prof = normalize_tiktok_profile_url(clean)
            if not re.fullmatch(r"https://www\.tiktok\.com/@[A-Za-z0-9._]{2,40}", prof or ""):
                invalid.append(tok)
                continue
            url = prof
        elif YT_URL_RE.match(clean):
            url = tok if tok.lower().startswith("http") else "https://" + tok
        else:
            invalid.append(tok)
            continue
        key = url.lower().replace("://tiktok.com", "://www.tiktok.com")
        if key not in seen:
            seen[key] = {"url": url, "platform": platform_of(url), "videos": []}
            profiles.append(seen[key])
        if video:
            seen[key]["videos"].append(video)
    return profiles, invalid


def bulk_add_profiles(data):
    """Adds many profiles in one go with 'download everything + keep watching for new uploads' defaults."""
    profiles, invalid = parse_profile_inputs(data.get("text", ""))
    quality = data.get("quality") or "default"
    order = data.get("download_order") or "default"
    start = bool(data.get("start", True))
    hours = float(data.get("auto_hours") or 0)
    existing = {_norm_channel_key(c): c for c in CFG["channels"]}
    added, duplicates = [], []
    for pr in profiles:
        probe = {"url": pr["url"], "content": "videos"}
        key = _norm_channel_key(probe)
        if key in existing:
            duplicates.append(existing[key]["name"])
            if start and existing[key].get("enabled", True):
                enqueue(existing[key]["id"], "bulk add (already added)", "all")
            continue
        ch = create_channel({"url": pr["url"], "quality": quality, "download_order": order,
                             "videos_per_run": -1, "max_videos": 0, "enabled": True})
        existing[key] = ch
        added.append(ch["name"])
        if start:
            enqueue(ch["id"], "bulk add", "all")
        elif ch.get("auto_name"):
            threading.Thread(target=lookup_channel_name, args=(ch["id"],), daemon=True).start()
    if "daily_limit" in data:
        with CFG_LOCK:
            CFG["settings"]["daily_limit"] = max(0, int(data.get("daily_limit") or 0))
            save_config()
    if hours > 0:
        set_auto_mode(hours, everything=False)
    if added:
        log("success", f"Bulk add: {len(added)} profile(s) added" + (", downloading now" if start else ""))
    return {"ok": True, "added": added, "duplicates": duplicates, "invalid": invalid}


def set_auto_mode(hours, everything=True, daily_limit=None):
    """One switch: check every N hours and (optionally) download ALL remaining videos of every profile."""
    hours = max(0.0, float(hours or 0))
    with CFG_LOCK:
        CFG["settings"]["auto_check_hours"] = hours
        if daily_limit is not None:
            CFG["settings"]["daily_limit"] = max(0, int(daily_limit))
        if everything:
            CFG["settings"]["default_videos_per_run"] = 0
            for c in CFG["channels"]:
                c["videos_per_run"] = -1
                c["max_videos"] = 0
        save_config()
    if hours > 0:
        STATE["last_auto"] = time.time() - hours * 3600 + 5      # first automatic check starts in a few seconds
        log("info", f"Auto mode ON: checking every {hours:g} h" + (" · downloading everything that is left" if everything else ""))
    else:
        log("info", "Auto mode OFF")



def repair_bad_channels():
    """Fixes profiles saved with glued/invalid handles such as @abc123https: (from pasted links with no line break)."""
    fixed = 0
    for ch in list(CFG["channels"]):
        if platform_of(ch.get("url", "")) != "tiktok":
            continue
        handles = re.findall(r"@([A-Za-z0-9._]+?)(?=https?:|$)", ch["url"].replace("://www.tiktok.com/", "://"))
        if not re.search(r"/@[A-Za-z0-9._]+?https?:", ch["url"]) and "http" not in ch["url"].split("/@", 1)[-1]:
            continue
        found = [h for h in re.findall(r"@([A-Za-z0-9._]{2,40})", re.sub(r"https?://[^@\s]*", " ", ch["url"].replace("https://www.tiktok.com/", " https://www.tiktok.com/ "))) if h]
        found = list(dict.fromkeys(found))
        if not found:
            continue
        first = found[0]
        with CFG_LOCK:
            ch["url"] = f"https://www.tiktok.com/@{first}"
            ch["name"] = f"@{first}"
            ch["folder"] = f"{first} (TikTok)"
            ch.pop("tt_secuid", None)
            save_config()
        fixed += 1
        log("success", f"Repaired a broken profile entry -> @{first}")
        for extra in found[1:]:
            url = f"https://www.tiktok.com/@{extra}"
            if not any(_norm_channel_key(c) == _norm_channel_key({"url": url, "content": "videos"}) for c in CFG["channels"]):
                create_channel({"url": url, "videos_per_run": -1})
    return fixed


def _norm_channel_key(ch_or_data):
    u = channel_url(ch_or_data, force_web_url=True).strip().rstrip("/").lower()
    u = u.replace("://youtube.com", "://www.youtube.com").replace("://tiktok.com", "://www.tiktok.com")
    pf = platform_of(u)
    content = "" if pf == "tiktok" else ch_or_data.get("content", "videos")
    return (pf, u, content)


class Handler(BaseHTTPRequestHandler):
    server_version = "TubeVaultPro/5.5"

    def log_message(self, *a):
        pass

    def _json(self, obj, code=200):
        body = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def _body(self):
        n = int(self.headers.get("Content-Length") or 0)
        if not n:
            return {}
        return json.loads(self.rfile.read(n).decode("utf-8"))

    def _guard(self):
        origin = self.headers.get("Origin")
        if origin and urlparse(origin).hostname not in ("127.0.0.1", "localhost"):
            self._json({"error": "forbidden"}, 403)
            return False
        return True

    def _serve_media(self, vid_id):
        with DB_LOCK:
            with db_conn() as conn:
                row = conn.execute("SELECT filepath FROM videos WHERE id = ?", (vid_id,)).fetchone()
        if not row or not os.path.isfile(row["filepath"]):
            return self._json({"error": "Media file not found"}, 404)
        fpath = os.path.abspath(row["filepath"])
        allowed_roots = [os.path.abspath(CFG["settings"]["download_root"])] + [
            os.path.abspath(channel_folder(c)) for c in CFG["channels"]
        ]
        if not any(fpath.startswith(r + os.sep) or fpath == r for r in allowed_roots):
            return self._json({"error": "Access denied"}, 403)

        file_size = os.path.getsize(fpath)
        ctype = mimetypes.guess_type(fpath)[0] or "application/octet-stream"
        range_hdr = self.headers.get("Range")
        start, end = 0, file_size - 1
        status = 200
        if range_hdr and range_hdr.startswith("bytes="):
            m = re.match(r"bytes=(\d*)-(\d*)", range_hdr)
            if m:
                if m.group(1):
                    start = int(m.group(1))
                if m.group(2):
                    end = min(int(m.group(2)), file_size - 1)
                if start <= end < file_size:
                    status = 206
                else:
                    self.send_response(416)
                    self.send_header("Content-Range", f"bytes */{file_size}")
                    self.end_headers()
                    return

        length = max(0, end - start + 1)
        self.send_response(status)
        self.send_header("Content-Type", ctype)
        self.send_header("Accept-Ranges", "bytes")
        self.send_header("Content-Length", str(length))
        if status == 206:
            self.send_header("Content-Range", f"bytes {start}-{end}/{file_size}")
        self.end_headers()
        try:
            with open(fpath, "rb") as f:
                f.seek(start)
                rem = length
                while rem > 0:
                    chunk = f.read(min(65536, rem))
                    if not chunk:
                        break
                    self.wfile.write(chunk)
                    rem -= len(chunk)
        except (BrokenPipeError, ConnectionResetError):
            pass

    def do_GET(self):
        u = urlparse(self.path)
        qs = parse_qs(u.query)
        if u.path in ("/", "/index.html"):
            index_path = os.path.join(STATIC, "index.html")
            if not os.path.isfile(index_path):
                return self._json({"error": "static/index.html is missing"}, 500)
            with open(index_path, "rb") as f:
                body = f.read()
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
        elif u.path == "/api/collector-script":
            script = COLLECTOR_JS.replace("__PORT__", str(PORT)).replace("__TOKEN__", CFG["settings"].get("collect_token", ""))
            self._json({"script": script})
        elif u.path == "/api/state":
            since = int(qs.get("since", ["0"])[0] or 0)
            self._json(public_state(since))
        elif u.path == "/api/library":
            res = query_library(
                q=qs.get("q", [""])[0],
                channel_id=qs.get("channel", [""])[0],
                platform=qs.get("platform", ["all"])[0],
                sort=qs.get("sort", ["newest"])[0],
                limit=int(qs.get("limit", ["250"])[0] or 250),
            )
            self._json(res)
        elif u.path.startswith("/api/media/"):
            tail = u.path.split("/")[-1]
            if tail.isdigit():
                self._serve_media(int(tail))
            else:
                self._json({"error": "Invalid media ID"}, 400)
        elif u.path == "/api/export/library.csv":
            data = query_library(limit=50000)["items"]
            buf = io.StringIO()
            w = csv.writer(buf)
            w.writerow(["ID", "Channel", "Platform", "Title", "Video ID", "Upload Date",
                        "Duration (sec)", "Size (MB)", "Resolution", "Format", "File Path"])
            for r in data:
                w.writerow([
                    r["id"], r["channel_name"], r["platform"], r["title"], r["video_id"],
                    r["upload_date"], r["duration"], round((r["filesize"] or 0) / (1024 * 1024), 2),
                    r["resolution"], r["ext"], r["filepath"]
                ])
            raw = buf.getvalue().encode("utf-8-sig")
            self.send_response(200)
            self.send_header("Content-Type", "text/csv; charset=utf-8")
            self.send_header("Content-Disposition", 'attachment; filename="TubeVault_Library.csv"')
            self.send_header("Content-Length", str(len(raw)))
            self.end_headers()
            self.wfile.write(raw)
        elif u.path == "/api/backup/export":
            snap = {
                "exported_at": datetime.now().isoformat(),
                "app": APP_NAME,
                "version": APP_VERSION,
                "settings": CFG["settings"],
                "channels": CFG["channels"],
            }
            raw = json.dumps(snap, indent=2, ensure_ascii=False).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Disposition", 'attachment; filename="TubeVault_Backup.json"')
            self.send_header("Content-Length", str(len(raw)))
            self.end_headers()
            self.wfile.write(raw)
        else:
            self._json({"error": "not found"}, 404)

    def _cors(self):
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Private-Network", "true")
        self.send_header("Access-Control-Allow-Headers", "*")
        self.send_header("Access-Control-Allow-Methods", "POST, OPTIONS")

    def do_OPTIONS(self):
        self.send_response(204)
        self._cors()
        self.send_header("Access-Control-Max-Age", "600")
        self.send_header("Content-Length", "0")
        self.end_headers()

    def _collect(self):
        """Browser collector endpoint: any origin may POST, but only with the secret token from the script."""
        qs = parse_qs(urlparse(self.path).query)
        tok = (qs.get("token", [""])[0] or "").encode("utf-8")
        good = (CFG["settings"].get("collect_token") or "").encode("utf-8")
        n = min(int(self.headers.get("Content-Length") or 0), 8 * 1024 * 1024)
        raw = self.rfile.read(n).decode("utf-8", errors="replace") if n else ""
        try:
            if not good or not hmac.compare_digest(tok, good):
                out, code = {"error": "bad token"}, 403
            else:
                out, code = collect_links(raw), 200
        except Exception as e:
            out, code = {"error": str(e)}, 400
        body = json.dumps(out, ensure_ascii=False).encode("utf-8")
        self.send_response(code)
        self._cors()
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_POST(self):
        if urlparse(self.path).path == "/api/collect":
            return self._collect()
        if not self._guard():
            return
        path = urlparse(self.path).path
        try:
            data = self._body()
            self._route(path, data)
        except Exception as e:
            log("error", f"API error on {path}: {e}")
            self._json({"error": str(e)}, 400)

    def _route(self, path, data):
        m = re.match(r"^/api/channels/([\w-]+)/(run|stop|open|edit|delete|reset|promote|links)$", path)
        if path == "/api/channels/add":
            if not data.get("url"):
                return self._json({"error": "Channel URL is required"}, 400)
            tt_fix_input(data)
            new_key = _norm_channel_key(data)
            dup = next((c for c in CFG["channels"] if _norm_channel_key(c) == new_key), None)
            if dup:
                return self._json({"error": f"This channel is already added as “{dup['name']}”."}, 409)
            ch = create_channel(data)
            if data.get("links_text"):
                add_links(ch, data["links_text"])
            if ch.get("auto_name") and not data.get("run"):
                threading.Thread(target=lookup_channel_name, args=(ch["id"],), daemon=True).start()
            return self._json({"ok": True, "id": ch["id"]})

        if m:
            cid, action = m.groups()
            ch = find_channel(cid)
            if not ch:
                return self._json({"error": "Channel not found"}, 404)
            if action == "links":
                added, total = add_links(ch, data.get("text", ""), bool(data.get("replace")))
                return self._json({"ok": True, "added": added, "total": total})
            if action == "run":
                m_arg = data.get("mode") if data.get("mode") in ("all", "scan", "new") else "new"
                enqueue(cid, "scan counts" if m_arg == "scan" else ("download all" if m_arg == "all" else "batch run"), m_arg, front=bool(data.get("front")))
            elif action == "promote":
                promote_job(cid)
            elif action == "stop":
                stop_job(cid, "■ Stop button on this profile")
            elif action == "open":
                open_path(channel_folder(ch))
            elif action == "edit":
                tt_fix_input(data)
                with CFG_LOCK:
                    if ("sample_video" in data and data["sample_video"] != ch.get("sample_video")) or \
                       ("url" in data and data["url"] != ch.get("url")):
                        ch.pop("tt_secuid", None)
                    for k in CHANNEL_FIELDS:
                        if k in data:
                            ch[k] = data[k]
                    if data.get("name"):
                        ch["auto_name"] = False
                    if data.get("folder"):
                        ch["auto_folder"] = False
                    save_config()
                if data.get("links_text"):
                    add_links(ch, data["links_text"])
                sync_library(cid)
            elif action == "reset":
                with CFG_LOCK:
                    ch["full_run_done"] = False
                    ch.pop("tt_secuid", None)
                    save_config()
                cp = profile_cache_path(cid)
                if os.path.exists(cp):
                    try:
                        os.remove(cp)
                    except OSError:
                        pass
                log("info", "Next run will re-resolve profile ID and scan full list", ch["name"])
            elif action == "delete":
                stop_job(cid, "profile removed")
                with CFG_LOCK:
                    CFG["channels"] = [c for c in CFG["channels"] if c["id"] != cid]
                    save_config()
                RUNTIME.pop(cid, None)
                for fp in (links_path(cid),):
                    if os.path.exists(fp):
                        try:
                            os.remove(fp)
                        except OSError:
                            pass
                log("info", "Channel removed from dashboard (files kept)", ch["name"])
            return self._json({"ok": True})

        if path == "/api/channels/bulk-add":
            if not (data.get("text") or "").strip():
                return self._json({"error": "Paste at least one profile link or @username"}, 400)
            res = bulk_add_profiles(data)
            if not (res["added"] or res["duplicates"]):
                return self._json({"error": "No valid TikTok/YouTube profile found in the pasted text."}, 400)
            return self._json(res)

        if path == "/api/auto-mode":
            set_auto_mode(data.get("hours", 0), bool(data.get("everything", True)), data.get("daily_limit"))
            return self._json({"ok": True})

        if path == "/api/run-all":
            mode = data.get("mode") if data.get("mode") in ("all", "scan", "new") else "new"
            ordered = sorted(CFG["channels"], key=lambda x: int(x.get("priority") or 0), reverse=True)
            n = sum(enqueue(c["id"], "scan counts" if mode == "scan" else ("download all" if mode == "all" else "batch run"), mode)
                    for c in ordered if c.get("enabled", True))
            return self._json({"ok": True, "queued": n})

        if path == "/api/stop-all":
            for c in CFG["channels"]:
                stop_job(c["id"], "toolbar ■ Stop button (all profiles)")
            return self._json({"ok": True})

        if path == "/api/queue/toggle-pause":
            STATE["queue_paused"] = not STATE["queue_paused"]
            log("info", "Queue paused (active downloads will finish)" if STATE["queue_paused"] else "Queue resumed")
            return self._json({"ok": True, "queue_paused": STATE["queue_paused"]})

        if path == "/api/settings":
            with CFG_LOCK:
                for k, v in data.items():
                    if k in DEFAULT_SETTINGS:
                        CFG["settings"][k] = v
                save_config()
            STATE["last_auto"] = time.time()
            sync_library()
            log("info", "Settings saved")
            return self._json({"ok": True})

        if path == "/api/backup/import":
            imp_settings = data.get("settings") or {}
            imp_channels = data.get("channels") or []
            added = 0
            with CFG_LOCK:
                for k, v in imp_settings.items():
                    if k in DEFAULT_SETTINGS:
                        CFG["settings"][k] = v
                existing_keys = {_norm_channel_key(c) for c in CFG["channels"]}
                for c in imp_channels:
                    if not isinstance(c, dict) or not c.get("url"):
                        continue
                    if platform_of(c["url"]) == "tiktok":
                        c["url"] = normalize_tiktok_profile_url(c["url"])
                    key = _norm_channel_key(c)
                    if key in existing_keys:
                        continue
                    c["id"] = uuid.uuid4().hex[:10]
                    CFG["channels"].append(c)
                    existing_keys.add(key)
                    added += 1
                save_config()
            sync_library()
            log("success", f"Backup imported ({added} new channel(s) restored)")
            return self._json({"ok": True, "added": added})

        if path == "/api/cookies/add":
            pid = uuid.uuid4().hex[:10]
            prof = {"id": pid, "name": data.get("name") or "Account", "type": data.get("type", "file"),
                    "created": time.time()}
            if prof["type"] == "file":
                try:
                    content = normalize_cookies(data.get("content", ""))
                except ValueError as e:
                    return self._json({"error": str(e)}, 400)
                prof["path"] = os.path.join(COOKIE_DIR, f"{pid}.txt")
                with open(prof["path"], "w", encoding="utf-8", newline="\n") as f:
                    f.write(content)
            else:
                prof["browser"] = data.get("browser", "firefox")
                prof["browser_profile"] = data.get("browser_profile", "")
            with CFG_LOCK:
                CFG["cookie_profiles"].append(prof)
                if not CFG["settings"].get("default_cookie_profile"):
                    CFG["settings"]["default_cookie_profile"] = pid
                save_config()
            log("info", f"Account added: {prof['name']}")
            return self._json({"ok": True, "id": pid})

        m = re.match(r"^/api/cookies/([\w-]+)/(delete|replace)$", path)
        if m:
            pid, action = m.groups()
            prof = find_profile(pid)
            if not prof:
                return self._json({"error": "Account not found"}, 404)
            if action == "replace":
                if prof.get("type") != "file" or not prof.get("path"):
                    return self._json({"error": "Only uploaded cookie files can be replaced."}, 400)
                try:
                    content = normalize_cookies(data.get("content", ""))
                except ValueError as e:
                    return self._json({"error": str(e)}, 400)
                with open(prof["path"], "w", encoding="utf-8", newline="\n") as f:
                    f.write(content)
                log("info", f"Cookies refreshed for account: {prof['name']}")
            else:
                with CFG_LOCK:
                    CFG["cookie_profiles"] = [p for p in CFG["cookie_profiles"] if p["id"] != pid]
                    if CFG["settings"].get("default_cookie_profile") == pid:
                        CFG["settings"]["default_cookie_profile"] = ""
                    for c in CFG["channels"]:
                        if c.get("cookie_profile") == pid:
                            c["cookie_profile"] = "default"
                    save_config()
                if prof.get("path") and os.path.exists(prof["path"]):
                    os.remove(prof["path"])
                log("info", f"Account removed: {prof['name']}")
            return self._json({"ok": True})

        if path == "/api/open-root":
            open_path(CFG["settings"]["download_root"])
            return self._json({"ok": True})

        if path == "/api/browse":
            return self._json({"path": browse_folder(data.get("initial", ""))})

        if path == "/api/update-ytdlp":
            log("info", "Updating yt-dlp (nightly) & curl_cffi for TikTok/YouTube…")
            out = subprocess.run([sys.executable, "-m", "pip", "install", "-U", "--pre", "yt-dlp[default]", "curl_cffi"],
                                 capture_output=True, text=True, timeout=600, **_popen_flags())
            check_env()
            if out.returncode == 0:
                log("success", f"yt-dlp nightly is now version {ENV['ytdlp']}")
            else:
                log("error", "yt-dlp update failed: " + (out.stderr or out.stdout)[-400:])
            return self._json({"ok": out.returncode == 0, "version": ENV["ytdlp"]})

        if path == "/api/test-connection":
            extra, prof = auth_args(None, "youtube")
            out = subprocess.run([sys.executable, "-m", "yt_dlp", "--simulate", "--no-warnings",
                                  "--print", "%(title)s", "https://www.youtube.com/watch?v=jNQXAC9IVRw"] + extra,
                                 capture_output=True, text=True, encoding="utf-8", errors="replace",
                                 timeout=120, **_popen_flags())
            ok = out.returncode == 0 and out.stdout.strip() != ""
            err = (out.stderr or "").strip().splitlines()
            err = err[-1] if err else ""
            proxy = resolve_proxy()
            used = ("system default (" + (system_proxy() or "none") + ")") if proxy is None else (proxy or "no proxy")
            if ok:
                msg = f"Connected to YouTube ✓ (proxy: {used}; account: {prof['name'] if prof else 'none'})"
                log("success", msg)
            else:
                hint = NET_HINT if ("SSL" in err or "Proxy" in err) else ""
                msg = f"Connection test failed (proxy: {used}): {err} {hint}".strip()
                log("error", msg)
            return self._json({"ok": ok, "message": msg})

        if path == "/api/test-tiktok":
            px = resolve_proxy()
            handlers = [] if px is None else [urllib.request.ProxyHandler({"http": px, "https": px} if px else {})]
            opener = urllib.request.build_opener(*handlers)
            try:
                with opener.open(urllib.request.Request("https://www.tiktok.com/", headers={"User-Agent": "Mozilla/5.0"}), timeout=20) as r:
                    return self._json({"ok": True, "message": f"tiktok.com reachable ✓ (HTTP {r.status})"})
            except urllib.error.HTTPError as e:
                return self._json({"ok": True, "message": f"tiktok.com reachable ✓ (HTTP {e.code})"})
            except Exception as e:
                return self._json({"ok": False, "message": f"Cannot reach tiktok.com: {e}. " + TIKTOK_NET_HINT})

        if path == "/api/recheck-env":
            check_env()
            return self._json({"ok": True, "env": ENV})

        if path == "/api/refresh-stats":
            sync_library()
            log("info", "Disk & SQLite media library synced")
            return self._json({"ok": True})

        return self._json({"error": "unknown endpoint"}, 404)


def main():
    if not CFG["settings"].get("collect_token"):
        CFG["settings"]["collect_token"] = uuid.uuid4().hex
        save_config()
    repair_bad_channels()
    check_env()
    log("info", f"{APP_NAME} v{APP_VERSION} starting · yt-dlp {ENV['ytdlp'] or 'NOT FOUND'} · "
                f"FFmpeg {'OK' if ENV['ffmpeg'] else 'missing'} · JS runtime {ENV['js_runtime'] or 'missing'} · "
                f"TikTok cffi {'OK' if ENV['impersonate'] else 'missing'}")
    sp = system_proxy()
    if sp:
        fixed = resolve_proxy()
        log("info", f"System proxy detected: {sp}" + (f" → using {fixed}" if fixed else ""))
    os.makedirs(CFG["settings"]["download_root"], exist_ok=True)
    _h = float(CFG["settings"].get("auto_check_hours") or 0)
    if _h > 0 and CFG["settings"].get("auto_check_on_start", True):
        STATE["last_auto"] = time.time() - _h * 3600 + 20          # first automatic check ~20 s after start
        log("info", "Auto mode is on: checking all profiles for new videos shortly")
    threading.Thread(target=sync_library, daemon=True).start()
    threading.Thread(target=scheduler, daemon=True).start()
    try:
        srv = ThreadingHTTPServer((HOST, PORT), Handler)
    except OSError:
        print(f"\nPort {PORT} is busy — another TubeVault instance is already running.\n"
              f"Close the older TubeVault window first if you just upgraded.\n")
        webbrowser.open(f"http://{HOST}:{PORT}")
        return
    url = f"http://{HOST}:{PORT}"
    print(f"\n  {APP_NAME} v{APP_VERSION} is running at {url}\n  Keep this window open. Close it to stop TubeVault.\n")
    if "--no-browser" not in sys.argv:
        threading.Timer(1.0, lambda: webbrowser.open(url)).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        for c in list(PROCS):
            stop_job(c)


if __name__ == "__main__":
    main()
