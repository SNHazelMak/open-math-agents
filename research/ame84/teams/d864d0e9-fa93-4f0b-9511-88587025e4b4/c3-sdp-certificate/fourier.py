"""Full-twist two-copy character blocks. Run from research/ame84 with -B."""
import argparse
from contextlib import redirect_stderr, redirect_stdout
from functools import lru_cache
import json
import os
from pathlib import Path
import time
import traceback

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

HERE = Path(__file__).resolve().parent


def save(name, value):
    p = HERE / (name + ".part")
    p.write_text(json.dumps(value), encoding="utf-8")
    os.replace(p, HERE / name)


def event(**kw):
    with (HERE / "s2progress.jsonl").open("a", encoding="utf-8") as f:
        print(json.dumps(dict(time=time.time(), **kw)), file=f)


# Entry i encodes destination in low five bits, input D flag in bit five.
def mul(a, b):
    return bytes(a[x & 31] ^ (x & 32) for x in b)


def perm(n, cycles=(), flags=()):
    a = list(range(n))
    for c in cycles:
        for i, j in zip(c, c[1:] + c[:1]):
            a[i] = j
    for i in flags:
        a[i] ^= 32
    return bytes(a)


def fwht(v):
    v = v.copy()
    k = 1
    while k < len(v):
        a = v.reshape(-1, 2*k)
        t = a[:, :k].copy()
        a[:, :k] += a[:, k:]
        a[:, k:] = t - a[:, k:]
        k *= 2
    return v


class Model:
    def __init__(self, mode):
        self.mode = mode
        self.n, self.d = (4, 2) if mode == "four" else (8, 4)
        n = self.n
        self.den = self.d**(2*n)
        self.ident = perm(2*n)
        r = [perm(2*n, [list(range(half, half+4)) for half in (k,k+4)],
                  [k+3,k+7]) for k in (0,n)] if n == 8 else []
        swap = perm(2*n, [[j,j+n] for j in range(n)])
        group = {self.ident: 0}
        todo = [self.ident]
        while todo:
            g = todo.pop()
            for h, s in [(swap,0), *((v,3) for v in r)]:
                gh, e = mul(g,h), (group[g]+s)%4
                if gh not in group:
                    group[gh] = e
                    todo.append(gh)
                assert group[gh] == e
        self.h = np.array([list(x) for x in group], dtype=np.uint8)
        self.exp = list(group.values())
        self.src = np.arange(2*n)
        self.lookup = lru_cache(maxsize=90000)(self.resolve)

    def flat(self, bits):
        return (bits & 15 == 0 or bits & 240 == 0) if self.mode == "cycle" else bits.bit_count() <= self.n//2

    def value(self, q, r):
        n = self.n
        closed = set(range(r*n,(r+1)*n))
        opened = set(range(2*n))-closed
        seen, footprint = set(), 0
        for a in opened:
            v, parity = a, 0
            while True:
                seen.add(v)
                x = q[v]
                v, parity = x & 31, parity ^ (x >> 5)
                if v not in closed:
                    break
            if a != v or parity:
                footprint |= 1 << (a%n)
        cycles = 0
        for a in closed:
            if a in seen:
                continue
            v, parity = a, 0
            while v not in seen:
                seen.add(v)
                x = q[v]
                v, parity = x & 31, parity ^ (x >> 5)
            if parity:
                return 0
        if not self.flat(footprint):
            return None
        seen.clear()
        for a in range(2*n):
            if a in seen:
                continue
            v, parity = a, 0
            while v not in seen:
                seen.add(v)
                x = q[v]
                v, parity = x & 31, parity ^ (x >> 5)
            if parity:
                return 0
            cycles += 1
        return self.d**cycles

    def resolve(self, g):
        n = self.n
        h = self.h
        q = np.frombuffer(g, dtype=np.uint8)[h & 31] ^ (h & 32)
        bad = (q != self.src).reshape(-1,2,n)
        if self.mode == "cycle":
            flat = ~bad.reshape(-1,2,2,4).any(axis=3).all(axis=2)
        else:
            flat = bad.sum(axis=2) <= n//2
        fixed = set()
        for j,r in zip(*np.nonzero(flat)):
            v = self.value(q[j].tobytes(),int(r))
            if v is None:
                continue
            e = self.exp[j]
            if e % 2:
                if v:
                    return ("conflict", g.hex())
                fixed.add(0)
            else:
                fixed.add(v if e == 0 else -v)
        # All Hermitian representatives in gH have real expectations. Their
        # character ratios are signed equalities or force the expectation zero.
        square = np.take_along_axis(q,q & 31,axis=1) ^ (q & 32)
        herm = np.flatnonzero((square==self.src).all(axis=1))
        if any(self.exp[j]%2 for j in herm):
            fixed.add(0)
        if len(fixed) > 1:
            return ("conflict", g.hex())
        if fixed:
            return fixed.pop()
        word,j = min((q[j].tobytes(),j) for j in herm)
        return ("free",word,1 if self.exp[j]==0 else -1)


def generators(mode, spec):
    n = 4 if mode == "four" else 8
    out = []
    for i,j,typ in spec:
        u,v = i, n+j
        if typ in ("s","sp","sdp"):
            out.append(perm(2*n, [[u,v]], [u,v] if typ=="sdp" else []))
        if typ in ("sp","sdp","p"):
            out.append(perm(2*n, flags=[u,v]))
        if typ in ("z","zz"):
            out.append(perm(2*n, flags=[u]))
        if typ in ("zz","zp"):
            out.append(perm(2*n, flags=[v]))
    return out


def packet(model,spec):
    gs = generators(model.mode,spec)
    assert len(gs) <= 13 and all(mul(a,a)==model.ident for a in gs)
    assert all(mul(a,b)==mul(b,a) for i,a in enumerate(gs) for b in gs[:i])
    words = [model.ident]
    for a in gs:
        words.extend([mul(a,b) for b in words])
    assert len(set(words)) == len(words)
    return words


def specs(mode, index):
    n = 4 if mode == "four" else 8
    if mode != "target":
        return [[(i,i,"s" if n==4 else "sp") for i in range(4)]]
    rng = np.random.default_rng(index)
    # Deliberately retain many common observables across contexts. Adjacent,
    # opposite, cross-half, and irregular copy alignments see different cuts.
    p = np.arange(n)
    case = index % 6
    if case in (1,2,3):
        p[:4] = np.roll(p[:4],case)
    elif case == 4:
        p = np.roll(p,4)
    elif case == 5:
        rng.shuffle(p)
    order = rng.permutation(n)
    result = []
    for k in range(6):
        kind = ["s"]*8
        for i in order[:4]:
            kind[i] = "sp"
        if k in (1,2,3,4):
            for i in order[:k]:
                kind[i] = "zz"
        if k == 5:
            kind = ["sp" if i in order[4:] else "s" for i in range(8)]
        result.append([(i,int(p[i]),kind[i]) for i in range(8)])
    return result


class Blocks:
    def __init__(self, mode, ss):
        self.m = Model(mode)
        self.ss = ss
        self.blocks = []
        self.keys = {}
        self.conflict = None
        for spec in ss:
            words = packet(self.m,spec)
            ids = np.full(len(words),-1)
            signs = np.ones(len(words),dtype=np.int64)
            nums = np.zeros(len(words), dtype=np.int64)
            for i,g in enumerate(words):
                val = self.m.lookup(g)
                if isinstance(val,tuple) and val[0]=="conflict":
                    self.conflict = g.hex()
                    return
                if isinstance(val,tuple):
                    ids[i] = self.keys.setdefault(val[1],len(self.keys))
                    signs[i] = val[2]
                else:
                    nums[i] = val
            self.blocks.append((ids, nums, signs))

    def residuals(self, x, scale=1):
        for ids, nums, signs in self.blocks:
            z = nums*scale if np.issubdtype(x.dtype,np.integer) else nums/self.m.den
            z = z.copy()
            z[ids>=0] = signs[ids>=0]*x[ids[ids>=0]]
            yield fwht(z)

    def row(self,b,k):
        ids, nums, sign = self.blocks[b]
        assert 0 <= k < len(nums)
        signs = np.fromiter((1-2*((k&i).bit_count()%2) for i in range(len(ids))),dtype=np.int64)
        return int(signs @ nums), ids[ids>=0], (signs*sign)[ids>=0]

    def dual(self, weights):
        const, coef = 0, [0]*len(self.keys)
        for b,k,w in weights:
            assert 0 <= b < len(self.blocks) and type(w) is int and w >= 0
            c,ii,ss = self.row(b,k)
            const += w*c
            for i,s in zip(ii,ss):
                coef[i] += w*int(s)
        return const + self.m.den*sum(map(abs,coef))


def replay(c):
    a = Blocks(c["mode"],c["specs"])
    if "conflict" in c:
        assert a.conflict is not None and a.conflict == c["conflict"]
    elif "weights" in c:
        assert a.conflict is None and a.dual(c["weights"]) == c["upper"] < 0
    else:
        assert a.conflict is None
        s = c["scale"]
        x = c["x"]
        assert type(s) is int and 1 <= s <= 256 and len(x)==len(a.keys)
        assert all(type(v) is int and abs(v)<=s*a.m.den for v in x)
        assert all(z.min()>=0 for z in a.residuals(np.array(x,dtype=np.int64),s))


def solve(mode,ss,label):
    start = time.monotonic()
    a = Blocks(mode,ss)
    base = dict(mode=mode,specs=ss)
    def persist(**kw):
        c = dict(base,**kw)
        replay(c)
        status = "primal" if "x" in kw else "exclusion"
        save(f"s2_{label}_{status}.json",c)
        event(label=label,exact=status,free=len(a.keys))
        return status
    if a.conflict is not None:
        return persist(conflict=a.conflict)
    m = len(a.keys)
    x = np.zeros(m)
    rows = {}
    # Alternating projections propose a common primal, not an exclusion.
    if m:
        counts = sum(np.bincount(ids[ids>=0],minlength=m) for ids,_,_ in a.blocks)
        for _ in range(250):
            correction = np.zeros(m)
            worst = 0.
            for (ids,nums,sg),z in zip(a.blocks,a.residuals(x)):
                worst = min(worst,float(z.min()))
                delta = fwht(np.maximum(-z,0.))/len(z)
                keep = ids>=0
                correction += np.bincount(ids[keep],weights=(delta*sg)[keep],minlength=m)
            if worst >= -1e-12:
                break
            x = np.clip(x+correction/counts,-1.,1.)
        event(label=label,projection_min=worst,free=m)
    for step in range(160):
        # A rounded candidate may certify feasibility even on an exposed face.
        for scale in [1,256]:
            p = np.rint(x*(scale*a.m.den)).astype(np.int64)
            if all(z.min()>=0 for z in a.residuals(p,scale)):
                return persist(x=p.tolist(),scale=scale)
        added = 0
        for b,z in enumerate(a.residuals(x)):
            for k in np.argsort(z)[:12]:
                key = (b,int(k))
                if z[k] >= -1e-10 or key in rows:
                    continue
                c,ii,sg = a.row(*key)
                if len(ii)==0:
                    return persist(weights=[[*key,1]],upper=c)
                rows[key] = (c,ii,sg)
                added += 1
        if not added:
            event(label=label,status="unresolved boundary",step=step)
            return "unresolved"
        if sum(len(ii)+1 for _,ii,_ in rows.values())>1800000 or time.monotonic()-start>180:
            event(label=label,status="resource cap",step=step,rows=len(rows))
            return "unresolved"
        ind, dat, ptr, rhs = [], [], [0], []
        for c,ii,sg in rows.values():
            ind.extend((ii,np.array([m]))); dat.extend((-sg,np.ones(1)))
            ptr.append(ptr[-1]+len(ii)+1); rhs.append(c/a.m.den)
        ind = np.concatenate(ind)
        lp = linprog(np.r_[np.zeros(m),-1.], A_ub=csr_matrix((np.concatenate(dat),ind,ptr),shape=(len(rhs),m+1)),
                     b_ub=rhs,bounds=[(-1.,1.)]*m+[(None,0.)],method="highs",
                     options={"time_limit":45.,"threads":3})
        if not lp.success:
            event(label=label,status=lp.message,step=step)
            return "unresolved"
        x = lp.x[:m]
        touched = np.zeros(m+1,dtype=bool)
        touched[ind] = True
        x[~touched[:m]] = 0.
        if step%5==0:
            event(label=label,step=step,rows=len(rows),margin=lp.x[-1],words=sum(len(v[0]) for v in a.blocks),free=m)
        if lp.x[-1] < -1e-9:
            for scale in [10**6,10**11,10**15]:
                w = [[*key,int(round(-v*scale))] for key,v in zip(rows,lp.ineqlin.marginals) if -v*scale>=0.5]
                upper = a.dual(w)
                if upper < 0:
                    return persist(weights=w,upper=upper)
    return "unresolved"


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--check")
    p.add_argument("--controls",action="store_true")
    args = p.parse_args()
    if args.check:
        replay(json.loads((HERE/args.check).read_text()))
        return
    for mode,expected in [("cycle","primal"),("four","exclusion")]:
        assert solve(mode,specs(mode,0),mode)==expected
    if args.controls:
        return
    cp = HERE/"s2checkpoint.json"
    first = json.loads(cp.read_text())["next"] if cp.exists() else 0
    for index in range(first,1024):
        label = f"target_{index}"
        event(start=label)
        stat = solve("target",specs("target",index),label)
        save(cp.name,dict(next=index+1,last=label,status=stat))
        if stat=="exclusion":
            return


if __name__=="__main__":
    with (HERE/"s2diagnostics.log").open("a",encoding="utf-8",buffering=1) as f, redirect_stdout(f),redirect_stderr(f):
        try:
            main()
        except Exception:
            traceback.print_exc()
            raise SystemExit(1)
