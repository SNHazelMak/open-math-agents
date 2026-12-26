"""REPL daemon for oeis-a233592 steps: each worker loads `import Mathlib` + statement + R2 + R2.H2.R1 once,
then checks proof bodies in that environment.
Run:  py -X utf8 repl_daemon.py [--workers 2] [--port 8741]
API:  POST /check  body = proof source (import lines are stripped)  -> {"rc":0|1,"out":"messages"}
      GET /health -> {"ready":k,"workers":n}
"""
import argparse, json, os, subprocess, threading, time, sys
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
FC=r"C:\Users\hazelmak\.oma-shared\formal-conjectures"
REPL=r"C:\Users\hazelmak\.oma-shared\repl\.lake\build\bin\repl.exe"
LEAN_BIN=os.path.join(os.path.expanduser("~"),".elan","toolchains","leanprover--lean4---v4.33.1","bin")
HERE=os.path.dirname(os.path.abspath(__file__)); UP=os.path.join(HERE,"..","upstream")
PREFIX_FILES=["oeis-a233592.lean","oeis-a233592.R2.lean","oeis-a233592.R2.H2.R1.lean"]
def body(t): return "\n".join(l for l in t.replace("\r\n","\n").split("\n") if not l.startswith("import "))
def prefix():
    s="import Mathlib\n"
    for f in PREFIX_FILES:
        s+=body(open(os.path.join(UP,f),encoding="utf-8-sig").read())+"\n"
    return s
def lean_path():
    pk=os.path.join(FC,".lake","packages")
    ps=[os.path.join(pk,d,".lake","build","lib","lean") for d in sorted(os.listdir(pk))]
    ps.append(os.path.join(FC,".lake","build","lib","lean")); ps.append(os.path.join(os.path.dirname(LEAN_BIN),"lib","lean"))
    return ";".join(ps)
class W:
    def __init__(s,i): s.i=i; s.p=None; s.env=None; s.lock=threading.Lock(); s.uses=0
    def send(s,obj,timeout):
        s.p.stdin.write(json.dumps(obj)+"\n\n"); s.p.stdin.flush()
        res={}; lines=[]
        def rd():
            while True:
                l=s.p.stdout.readline()
                if l=="": break
                if l.strip()=="" and lines: break
                if l.strip(): lines.append(l)
            res["t"]="".join(lines)
        th=threading.Thread(target=rd,daemon=True); th.start(); th.join(timeout)
        if th.is_alive(): raise TimeoutError()
        return json.loads(res.get("t") or "{}")
    def start(s):
        s.env=None
        if s.p:
            try: s.p.kill()
            except Exception: pass
        e=dict(os.environ); e["LEAN_PATH"]=lean_path(); e["PATH"]=LEAN_BIN+";"+e["PATH"]
        s.p=subprocess.Popen([REPL],cwd=FC,env=e,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True,encoding="utf-8",bufsize=1)
        t=time.time(); r=s.send({"cmd":prefix()},7200)
        errs=[m for m in r.get("messages",[]) if m.get("severity")=="error"]
        if errs: print("prefix errors",errs[:3],flush=True)
        s.env=r.get("env"); s.uses=0
        print(f"worker {s.i} ready env={s.env} in {time.time()-t:.0f}s",flush=True)
    def check(s,src):
        with s.lock:
            if s.env is None or s.uses>=30: s.start()
            s.uses+=1
            try: r=s.send({"cmd":body(src),"env":s.env},3600)
            except TimeoutError:
                s.start(); return {"rc":1,"out":"TIMEOUT"}
            msgs=r.get("messages",[]); out=[]; bad=False
            for m in msgs:
                sev=m.get("severity"); pos=m.get("pos",{})
                out.append(f"{sev} line {pos.get('line')}:{pos.get('column')}: {m.get('data')}")
                if sev=="error": bad=True
            for sg in r.get("sorries",[]) or []: out.append("SORRY at "+str(sg.get("pos"))); bad=True
            if "message" in r: out.append(str(r["message"])); bad=True
            return {"rc":1 if bad else 0,"out":"\n".join(out)}
workers=[]
class H(BaseHTTPRequestHandler):
    def log_message(s,*a): pass
    def do_GET(s):
        d=json.dumps({"ready":sum(1 for w in workers if w.env is not None),"workers":len(workers)}).encode()
        s.send_response(200); s.end_headers(); s.wfile.write(d)
    def do_POST(s):
        n=int(s.headers.get("Content-Length",0)); src=s.rfile.read(n).decode("utf-8")
        while True:
            for w in workers:
                if not w.lock.locked() and w.env is not None:
                    r=w.check(src); d=json.dumps(r).encode(); s.send_response(200); s.end_headers(); s.wfile.write(d); return
            time.sleep(1)
if __name__=="__main__":
    ap=argparse.ArgumentParser(); ap.add_argument("--workers",type=int,default=2); ap.add_argument("--port",type=int,default=8741); ap.add_argument("--set",default="r2"); a=ap.parse_args()
    if a.set=="r1": PREFIX_FILES[:]=["oeis-a233592.lean","oeis-a233592.R1.lean"]
    if a.set=="r3odd": PREFIX_FILES[:]=["oeis-a233592.lean","oeis-a233592.R3.lean","oeis-a233592.R3.H2.R1.lean","oeis-a233592.R3.H2.R1.H2.R1.lean"]
    if a.set=="r3even": PREFIX_FILES[:]=["oeis-a233592.lean","oeis-a233592.R3.lean","oeis-a233592.R3.H2.R1.lean","oeis-a233592.R3.H2.R1.H1.R1.lean"]
    workers=[W(i) for i in range(a.workers)]
    for w in workers: threading.Thread(target=w.start,daemon=True).start()
    ThreadingHTTPServer(("127.0.0.1",a.port),H).serve_forever()


