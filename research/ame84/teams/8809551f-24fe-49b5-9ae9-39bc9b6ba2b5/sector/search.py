"""Cayley shell starts followed by optimization on the entire character space."""
import argparse
import contextlib
import json
import os
from pathlib import Path
import sys
import time

import numpy as np
from scipy.optimize import minimize
from scipy.special import logsumexp

OUT = Path(__file__).resolve().parent
ROOT = OUT.parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "notes/aletheia/d92ee5fb-323e-4e01-afa9-c546b27d9322"))
from engine.core import Problem
import cayley

P = Problem(8, 4)
A, B = (0, 4, 2, 6), (1, 3, 7, 5)
ORDER = A[::-1] + B[::-1]
FLOOR = 2*np.sqrt(3)-3
PI = dict(zip(A+B, A[1:]+A[:1]+B[1:]+B[:1]))


def atomic(path, data):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, indent=2))
    os.replace(tmp, path)


def log(**fields):
    with (OUT / "progress.jsonl").open("a") as f:
        print(json.dumps(dict(time=time.time(), **fields)), file=f)


def save_state(x):
    with (OUT/"state.tmp").open("wb") as f:
        np.save(f,x)
    os.replace(OUT/"state.tmp", OUT/"best_state.npy")


def tensor(m):
    return m.reshape(P.shape).transpose(np.argsort(ORDER))


def physical(x):
    y = x.copy()
    for k in range(8):
        z = y.swapaxes(0, k)
        a, b = z[:2].copy(), z[2:].copy()
        z[:2], z[2:] = a+b, a-b
    return y / 16


class Sector:
    def __init__(self):
        with (OUT / "chart.log").open("a") as f, contextlib.redirect_stdout(f):
            o, dest, phase, coords, mat, _ = cayley.gauge(4, 2)
        self.o, self.dest, self.phase = o, dest, (1j)**phase
        self.coords = np.array(coords).T
        weights = 8*self.coords[-1]
        self.constraint = mat/np.sqrt(weights)
        self.projector = np.linalg.solve(self.constraint@self.constraint.T, self.constraint)
        w = np.arange(256)
        r = w.copy()
        r[o] = np.roll(o, -1, axis=1)
        i = np.repeat(o[:, 0], 256)
        j = np.tile(w, 32)
        ix = np.arange(65536).reshape(P.shape).transpose(ORDER).reshape(256, 256)
        rows = []
        for _ in range(8):
            rows.append(ix[i, j])
            i, j = r[i], r[j]
        self.idx = np.array(rows)
        self.ph = (1j)**np.arange(8)[:, None]/np.sqrt(8)
        seen = set()
        self.cuts = []
        for cut in P.cuts:
            s = frozenset(cut[0])
            if s in seen:
                continue
            self.cuts.append(cut)
            for _ in range(4):
                seen.update((s, frozenset(range(8))-s))
                s = frozenset(PI[k] for k in s)
        assert len(self.cuts) == 13

    def start(self, rng, radius):
        a,b,d,im,mult = self.coords
        v = rng.normal(size=len(a))
        v -= self.constraint.T@(self.projector@v)
        v *= np.sqrt(radius)/np.linalg.norm(v)
        vals = v / np.sqrt(8*mult)
        assert np.max(np.abs(self.constraint@v)) < 1e-8
        h = np.zeros((256,256), complex)
        t = vals * np.where(im,1j,1)
        for k in range(8):
            i,j = self.o[a,k], self.o[b,(k+d)%8]
            np.add.at(h,(i,j),t)
            m = mult==2
            np.add.at(h,(j[m],i[m]),t[m].conj())
        assert np.isclose(np.vdot(h,h).real,radius)
        eye = np.eye(256)
        u = np.empty_like(h)
        u[self.dest] = self.phase[:,None]*(2*np.linalg.solve(eye-1j*h,eye)-eye)
        x = tensor(u/16)
        c = self.pack(x)
        assert np.linalg.norm(self.unpack(c)-x)<1e-11
        return c

    def unpack(self,c):
        x = np.empty(65536,complex)
        x[self.idx] = self.ph*c
        return x.reshape(P.shape)

    def pack(self,x):
        return np.sum(self.ph.conj()*x.ravel()[self.idx],axis=0)


class Full:
    cuts = P.cuts
    unpack = staticmethod(lambda c:c.reshape(P.shape))
    pack = staticmethod(lambda x:x.ravel())


class Run:
    def __init__(self, space, threshold):
        self.space, self.best = space, threshold
        self.low = np.inf
        self.best_c = None

    def score(self,c, record=True):
        c = c/np.linalg.norm(c)
        x = physical(self.space.unpack(c))
        x /= np.linalg.norm(x)
        err = P.metrics(x)["max_err"]
        if record and err < self.low:
            self.low, self.best_c = err, c.copy()
        if record and err < self.best:
            self.best = err
            save_state(x)
            log(event="incumbent", error=err, space=type(self.space).__name__)
        return err

    def evaluate(self,v, beta=None, gradients=True):
        c = np.ascontiguousarray(v).view(np.complex128)
        norm = np.linalg.norm(c)
        c = c/norm
        x = self.space.unpack(c)
        gs, es = [], []
        for cut in self.space.cuts:
            m = np.ascontiguousarray(P.flatten(x,cut))
            r = 256*(m@m.conj().T)
            r.flat[::257] -= 1
            es.append(np.vdot(r,r).real/256)
            if gradients:
                g = self.space.pack(P.unflatten(4*(r@m),cut))
                gs.append(((g-c*np.vdot(c,g).real)/norm).view(float))
        es = np.array(es)
        if np.max(es) < (self.best+1e-12)**2:
            self.score(c)
        if not gradients:
            return es.max()
        gs = np.array(gs)
        if beta is None:
            return es, gs
        s = logsumexp(beta*(es-es.max()))
        return es.max()+s/beta, np.exp(beta*(es-es.max())-s)@gs

    def optimize(self,c, budget, steps):
        v = np.ascontiguousarray(c).view(float)
        for beta, it in zip((6,60,500), budget):
            res = minimize(self.evaluate,v,args=(beta,),method="L-BFGS-B",jac=True,
                           options=dict(maxiter=it,maxcor=7,ftol=1e-14,gtol=1e-10))
            v = res.x.copy()/np.linalg.norm(res.x)
            log(event="smooth",beta=beta,iterations=int(res.nit),error=self.score(v.view(complex)))
        # Solve the simplex dual of min_d max_j(e_j+g_j.d)+||d||²/(2t).
        t = .25
        status = "budget"
        for k in range(steps):
            es, gs = self.evaluate(v)
            gram = gs@gs.T
            def dual(w):
                q = t*gram@w
                return .5*w@q-es@w,q-es
            w = np.zeros(es.size)
            w[es.argmax()] = 1
            sol = minimize(dual,w,jac=True,method="SLSQP",bounds=[(0,1)]*len(w),
                           constraints=[dict(type="eq",fun=lambda u:u.sum()-1,
                                             jac=lambda u:np.ones_like(u))],
                           options=dict(ftol=1e-13,maxiter=80))
            direction = -t*(sol.x@gs)
            pred = es.max()-(es+gs@direction).max()
            if pred<1e-13 and sol.success:
                status = "small_model_decrease"
                break
            for j in range(10):
                trial = v + 2.**(-j)*direction
                if self.evaluate(trial,gradients=False)<es.max()-1e-4*2.**(-j)*max(pred,0):
                    v = trial/np.linalg.norm(trial)
                    t = np.clip(t*(1.4 if j==0 else .7),.002,2)
                    break
            else:
                status = "line_search_stall"
                break
        return self.score(v.view(complex)), status


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--seed",type=int,default=880955)
    p.add_argument("--smoke",action="store_true")
    args = p.parse_args()
    rng = np.random.default_rng(args.seed)
    sec = Sector()
    incumbent = np.load(ROOT/"evo/best_state.npy").reshape(P.shape)
    incumbent = incumbent / np.linalg.norm(incumbent)
    threshold = P.metrics(incumbent)["max_err"]
    if not args.smoke and not (OUT/"best_state.npy").exists():
        save_state(incumbent)
    ends = []
    for i in range(1000):
        # Stratified log radii; starts remain independent of the incumbent.
        frac = ((i*3 % 8) + rng.random())/8
        radius = (3840/17)*(65280/(3840/17))**frac
        c = sec.start(rng,radius)
        run = Run(sec, threshold)
        log(event="start",index=i,radius=radius,error=run.score(c))
        if args.smoke:
            v = c.view(float)
            direction = rng.normal(size=v.size)
            direction /= np.linalg.norm(direction)
            f,g = run.evaluate(v,6)
            h = 2e-6
            fd = (run.evaluate(v+h*direction,6)[0]-run.evaluate(v-h*direction,6)[0])/(2*h)
            assert abs(fd-g@direction)<2e-7
            es,_ = run.evaluate(v)
            assert np.isclose(es.max(),run.low**2,atol=1e-11)
            x = physical(sec.unpack(c))
            perm = np.argsort([PI[j] for j in range(8)])
            sign = np.array([1,1,-1,-1])
            tx = x.transpose(perm)*sign.reshape(4,*([1]*7))*sign.reshape(1,4,*([1]*6))
            assert np.linalg.norm(tx+1j*x)<1e-12
            result,status = run.optimize(c,[1,1,1],1)
            log(event="smoke",directional_difference=float(fd-g@direction),endpoint=result,status=status)
            return
        long = i%4==3
        result,status = run.optimize(c, [80,100,100] if long else [28,36,36], 50 if long else 20)
        ends.append(dict(index=i,radius=radius,error=result,status=status,long=long,
                         lowest_rescored=run.low))
        bins = {}
        for e in ends:
            z = e["error"]
            key = "within_1e-8_of_floor" if abs(z-FLOOR)<=1e-8 else f"{z:.4f}"
            bins[key] = bins.get(key,0)+1
        atomic(OUT/"histogram.json",dict(completed=len(ends),counts=bins,endpoints=ends,
               lowest_endpoint=min(e["error"] for e in ends),
               lowest_rescored=min(e["lowest_rescored"] for e in ends),floor_tolerance=1e-8))
        log(event="endpoint", **ends[-1])
        if run.best < threshold:
            release = Run(Full(),run.best)
            release.optimize(sec.unpack(run.best_c).ravel(),[10,12,16],8)
            threshold = release.best
        with (OUT/"notebook.md").open("a") as f:
            print(f"\n- Numerical, re-scored sector endpoint {i}: {result:.15g} ({status}); "
                  f"shell radius squared {radius:.10g}. Replay the job command above, seed {args.seed}.",file=f)


if __name__=="__main__":
    main()
