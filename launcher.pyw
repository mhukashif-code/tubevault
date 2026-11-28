import os, sys, socket, subprocess, threading, time, shutil, webbrowser
HERE = os.path.dirname(os.path.abspath(__file__))
os.chdir(HERE); sys.path.insert(0, HERE)
LOGDIR = os.path.join(os.environ.get("LOCALAPPDATA", HERE), "TubeVault")
os.makedirs(LOGDIR, exist_ok=True)
if sys.stdout is None or sys.stderr is None:          # pythonw has no console
    sys.stdout = sys.stderr = open(os.path.join(LOGDIR, "app.log"), "a", buffering=1, encoding="utf-8")
os.environ["PATH"] = os.path.join(HERE, "tools") + os.pathsep + os.environ.get("PATH", "")
PORT = int(os.environ.get("TUBEVAULT_PORT", "8765"))
URL = "http://127.0.0.1:%d" % PORT

def up():
    try:
        socket.create_connection(("127.0.0.1", PORT), 0.5).close(); return True
    except OSError:
        return False

def browser():
    pf = [os.environ.get("ProgramFiles(x86)", ""), os.environ.get("ProgramFiles", ""), os.environ.get("LOCALAPPDATA", "")]
    for sub in (r"Microsoft\Edge\Application\msedge.exe", r"Google\Chrome\Application\chrome.exe"):
        for b in pf:
            p = os.path.join(b, sub)
            if b and os.path.exists(p): return p
    return shutil.which("msedge") or shutil.which("chrome")

def window():
    exe = browser()
    if not exe:
        webbrowser.open(URL); return None
    prof = os.path.join(LOGDIR, "window")
    return subprocess.Popen([exe, "--app=" + URL, "--user-data-dir=" + prof, "--no-first-run", "--window-size=1280,860"])

def main():
    if up():
        window(); return
    sys.argv = [sys.argv[0], "--no-browser"]
    import app
    threading.Thread(target=app.main, daemon=True).start()
    for _ in range(80):
        if up(): break
        time.sleep(0.5)
    p = window()
    if p is None:
        while True: time.sleep(3600)
    p.wait()                                           # closing the window stops TubeVault
    try:
        for c in list(app.PROCS): app.stop_job(c)
    except Exception:
        pass
    os._exit(0)

main()
