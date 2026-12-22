"""Lean check daemon: keeps N leanprover-community/repl processes with `import Mathlib` loaded, so a candidate check
takes seconds instead of minutes (a cold `import Mathlib` takes 2-15 min on this shared, CPU-saturated machine).

Run:   py tools\\lean_daemon.py [--workers 3] [--port 8737]
API:   POST /check  body = Lean source WITHOUT the `import Mathlib` line  ->  {"rc": 0|1, "out": "<messages>"}
       GET  /health -> {"ready": k, "workers": n}
tools/score.py uses it automatically when it is up (falls back to `lake env lean` otherwise).
"""
import argparse, json, os, queue, subprocess, threading, time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

FC = os.environ.get("OMA_FC", r"C:\Users\hazelmak\.oma-shared\formal-conjectures")
REPL = r"C:\Users\hazelmak\.oma-shared\repl\.lake\build\bin\repl.exe"
LEAN_BIN = os.path.join(os.path.expanduser("~"), ".elan", "toolchains", "leanprover--lean4---v4.33.1", "bin")
MAX_USES = 40
TIMEOUT = 600


def lean_path():
    pk = os.path.join(FC, ".lake", "packages")
    paths = [os.path.join(pk, d, ".lake", "build", "lib", "lean") for d in sorted(os.listdir(pk))]
    paths.append(os.path.join(FC, ".lake", "build", "lib", "lean"))
    paths.append(os.path.join(os.path.dirname(LEAN_BIN), "lib", "lean"))
    return ";".join(paths)


class Worker:
    def __init__(self, idx):
        self.idx, self.proc, self.uses, self.ready = idx, None, 0, False
        self.lock = threading.Lock()

    def _send(self, obj, timeout):
        data = json.dumps(obj) + "\n\n"
        self.proc.stdin.write(data)
        self.proc.stdin.flush()
        result, lines = {}, []

        def reader():
            while True:
                line = self.proc.stdout.readline()
                if line == "":
                    break
                if line.strip() == "" and lines:
                    break
                if line.strip():
                    lines.append(line)
            result["text"] = "".join(lines)

        t = threading.Thread(target=reader, daemon=True)
        t.start()
        t.join(timeout)
        if t.is_alive():
            raise TimeoutError()
        return json.loads(result.get("text") or "{}")

    def start(self):
        self.ready = False
        if self.proc:
            try:
                self.proc.kill()
            except Exception:
                pass
        env = dict(os.environ, LEAN_PATH=lean_path(), PATH=LEAN_BIN + ";" + os.environ.get("PATH", ""))
        self.proc = subprocess.Popen([REPL], cwd=FC, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                     stderr=subprocess.DEVNULL, text=True, encoding="utf-8", bufsize=1)
        t0 = time.time()
        r = self._send({"cmd": "import Mathlib"}, 3600)
        self.uses = 0
        self.ready = r.get("env") == 0
        print(f"worker {self.idx} ready={self.ready} in {time.time() - t0:.0f}s", flush=True)

    def check(self, src, prefix=None):
        with self.lock:
            if not self.ready or self.uses >= MAX_USES:
                self.start()
                self.cache = {}
            self.uses += 1
            env = 0
            if prefix:
                self.cache = getattr(self, "cache", {})
                key = hash(prefix)
                if key not in self.cache:
                    try:
                        pr = self._send({"cmd": prefix, "env": 0}, TIMEOUT * 3)
                    except TimeoutError:
                        self.start()
                        self.cache = {}
                        return {"rc": -1, "out": "TIMEOUT (prefix)"}
                    if "env" not in pr or any(m.get("severity") == "error" for m in pr.get("messages", [])):
                        return {"rc": 1, "out": "error: prefix layers fail to compile"}
                    self.cache[key] = pr["env"]
                env = self.cache[key]
            try:
                r = self._send({"cmd": src, "env": env}, TIMEOUT)
            except TimeoutError:
                self.start()
                return {"rc": -1, "out": "TIMEOUT"}
            msgs = r.get("messages", [])
            out = "\n".join(f"{m.get('pos', {}).get('line', '?')}:{m.get('pos', {}).get('column', '?')}: "
                            f"{m.get('severity')}: {m.get('data')}" for m in msgs)
            if "message" in r and not msgs:
                out += "\nerror: " + str(r["message"])
            rc = 1 if any(m.get("severity") == "error" for m in msgs) or ("message" in r and "env" not in r) else 0
            for _ in r.get("sorries") or []:
                out += "\nwarning: declaration uses 'sorry'"
            return {"rc": rc, "out": out}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--port", type=int, default=8737)
    a = ap.parse_args()
    workers = [Worker(i) for i in range(a.workers)]
    pool = queue.Queue()
    for w in workers:
        threading.Thread(target=lambda w=w: (w.start(), pool.put(w)), daemon=True).start()

    class H(BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass

        def _reply(self, obj):
            b = json.dumps(obj).encode()
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(b)))
            self.end_headers()
            self.wfile.write(b)

        def do_GET(self):
            self._reply({"ready": sum(w.ready for w in workers), "workers": len(workers)})

        def do_POST(self):
            src = self.rfile.read(int(self.headers.get("Content-Length", 0))).decode("utf-8")
            prefix = None
            if self.path.startswith("/checkjson"):
                j = json.loads(src)
                src, prefix = j["src"], j.get("prefix")
            w = pool.get()
            try:
                res = w.check(src, prefix)
            finally:
                pool.put(w)
            self._reply(res)

    print(f"listening on 127.0.0.1:{a.port}", flush=True)
    ThreadingHTTPServer(("127.0.0.1", a.port), H).serve_forever()


if __name__ == "__main__":
    main()
