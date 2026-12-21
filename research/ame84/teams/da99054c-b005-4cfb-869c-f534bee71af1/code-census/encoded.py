"""Symmetry-free 16-qubit code census. Run from research/ame84."""
import argparse
import hashlib
import itertools
import json
import logging
import os
from pathlib import Path
import sqlite3
import sys
import time

import numpy as np
from scipy.optimize import minimize
from scipy.sparse import csr_matrix

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from engine.core import Problem

P = Problem(8, 4)
D = (4,) * 8
C = 2*np.sqrt(3.) - 3
MASK = 65535
IDX = np.arange(65536)
PAR = np.array([i.bit_count() & 1 for i in range(65536)], np.int8)
SUP = np.array([sum(bool(i & (3 << (2*j))) << j for j in range(8)) for i in range(65536)], np.uint8)
WT = np.array([i.bit_count() for i in range(256)], np.uint8)
CUTS = [sum(3 << (2*j) for j in c) for c in itertools.combinations(range(8), 4)]
BINS = [0,.40,.45,C-1e-8,C+1e-8,.48,.50,.55,.60,.65,.70,.75,.80,.85,.90,1,1.1,1.25,1.5,2,4,256]


def dual(p):
    return ((p & MASK) << 16) | (p >> 16)


def sp(a,b):
    return (a & dual(b)).bit_count() & 1


def kernel(rows, mask):
    """Nullspace using only the selected bit positions."""
    piv = {}
    for r in rows:
        r &= mask
        while r:
            p = r & -r
            if p not in piv:
                piv[p] = r
                break
            r ^= piv[p]
    out = []
    for i in range(32):
        x = 1 << i
        if not (x & mask) or x in piv:
            continue
        for p,r in sorted(piv.items(), reverse=True):
            if (r & x).bit_count() & 1:
                x |= p
        out.append(x)
    return out


def span(rows):
    out = [0]
    for r in rows:
        out += [x ^ r for x in out]
    return out


def logical(s):
    basis = kernel([dual(x) for x in s], 0xffffffff)
    xs, zs = [], []
    while basis:
        x = basis.pop()
        j = next((i for i,y in enumerate(basis) if sp(x,y)), None)
        if j is None:
            continue
        z = basis.pop(j)
        xs.append(x)
        zs.append(z)
        basis = [v ^ (x if sp(v,z) else 0) ^ (z if sp(v,x) else 0) for v in basis]
    assert len(xs) == 16-len(s)
    return xs,zs


def labels(s, xs, zs, cuts):
    checks = [dual(v) for v in s]
    logs = [dual(v) for v in zs+xs]
    for mask in cuts:
        ns = kernel(checks, mask | (mask << 16))
        cols = [sum(((v & r).bit_count() & 1) << j for j,r in enumerate(logs)) for v in ns]
        yield span(cols)[1:]


def supports(words):
    return SUP[((words >> 16) | words) & MASK]


def combo(mask,rows):
    out = 0
    while mask:
        b = mask & -mask
        out ^= rows[b.bit_length()-1]
        mask -= b
    return out


def generate(k,rng,uniform=False,base=()):
    s = list(base)
    words = np.array(span(s), np.uint32)
    while len(s) < 16-k:
        ns = kernel([dual(v) for v in s], 0xffffffff)
        if not uniform and len(s) >= 12:
            xs,zs = logical(s)
            allowed = np.ones(1 << (2*len(xs)), bool)
            allowed[0] = False
            for lab in labels(s,xs,zs,CUTS):
                allowed[lab] = False
            choices = np.flatnonzero(allowed)
            if not len(choices):
                return None
            v = combo(int(rng.choice(choices)), xs+zs)
        else:
            for _ in range(80):
                v = combo(int(rng.integers(1,1 << len(ns))),ns)
                w = words ^ np.uint32(v)
                if uniform:
                    if not np.any(w == 0):
                        break
                elif not np.any(WT[supports(w)] < 5):
                    break
            else:
                return None
        words = np.concatenate((words, words ^ np.uint32(v)))
        s.append(v)
    if uniform and np.any(WT[supports(words[1:])] < 5):
        return None
    return s


PROFILE = [np.array([i for i in range(256) if i & m == m], int)
           for m in range(256) if m.bit_count() in (1,2)]


def fingerprint(s):
    count = np.bincount(supports(np.array(span(s),np.uint32)),minlength=256)
    # Explicit cardinality partition; all rows are permuted under party relabelling.
    rows = sorted(tuple(sorted(zip(WT[ids].tolist(),count[ids].tolist()))) for ids in PROFILE)
    return hashlib.sha256(repr(rows).encode()).hexdigest()


def pauli(v,p):
    a,b = p & MASK,p >> 16
    return (1j**((a&b).bit_count()%4))*(1-2*PAR[IDX & b])*v


def act(v,p):
    return pauli(v,p)[IDX ^ (p & MASK)]


def basevector(s,zs,signs):
    # Fixed generic vector avoids a zero overlap for nontrivial diagonal generators.
    rng = np.random.default_rng(998)
    v = rng.normal(size=65536)+1j*rng.normal(size=65536)
    for g,sg in zip(s+zs,signs+[1]*len(zs)):
        v = (v+sg*act(v,g))/2
    return v / np.linalg.norm(v)


def columns(s,xs,zs,signs):
    v = basevector(s,zs,signs)
    prev = 0
    for i in range(1 << len(xs)):
        gray = i ^ (i >> 1)
        if i:
            v = act(v,xs[(gray^prev).bit_length()-1])
        yield gray,v
        prev = gray


class Encoded:
    def __init__(self,s):
        self.s = s
        self.x,self.z = logical(s)
        self.d = d = 1 << len(self.x)
        cuts = []
        for lab in labels(s,self.x,self.z,[c for c in CUTS if c & 1]):
            assert 0 not in lab and len(lab)==len(set(lab))
            cuts.append(lab)
        self.ids = ids = np.array(sorted(set(itertools.chain.from_iterable(cuts))),int)
        self.mat = csr_matrix(np.array([[int(q in setlab) for q in ids] for setlab in map(set,cuts)],float))
        a = (ids % d)[:,None]
        b = (ids // d)[:,None]
        self.perm = np.arange(d) ^ a
        self.phase = (1-2*PAR[self.perm & b])*(1j**np.array([int(t).bit_count()%4 for t in (a&b).ravel()]))[:,None]

    def evaluate(self,y):
        d = self.d
        n = max(np.linalg.norm(y), 1e-100)
        v = (y[:d]+1j*y[d:])/n
        pv = self.phase*v[self.perm]
        ex = np.einsum('ij,j->i',pv,v.conj()).real
        f = self.mat @ (ex*ex)
        w = (4/n)*ex[:,None]*pv
        jac = self.mat @ np.concatenate((w.real,w.imag),axis=1) - (4/n**2)*f[:,None]*y
        return f,jac

    def search(self,rng,nstarts,refine=False,initial=None,observe=None):
        d = self.d
        best = (np.inf,None)
        for i in range(nstarts):
            y = initial.copy() if initial is not None and i==0 else rng.standard_normal(2*d)
            y /= np.linalg.norm(y)
            for beta in ((40,200) if not refine else (40,260,1500)):
                def fun(y):
                    f,j = self.evaluate(y)
                    m = f.max()
                    w = np.exp(beta*(f-m))
                    return m+np.log(w.sum())/beta,(w/w.sum()) @ j
                y = minimize(fun,y,jac=True,method="L-BFGS-B",options={"maxiter":65 if refine else 25,"ftol":1e-12}).x
            y /= np.linalg.norm(y)
            value = np.sqrt(self.evaluate(y)[0].max())
            if value < best[0]:
                best = value,y.copy()
                if observe:
                    observe(value,y)
        if refine:
            cache = [None,None]
            def at(x):
                if cache[0] is None or not np.array_equal(x[:-1],cache[0]):
                    cache[:] = [x[:-1].copy(),self.evaluate(x[:-1])]
                return cache[1]
            cons = [{"type":"ineq","fun":lambda x:x[-1]-at(x)[0],"jac":lambda x:np.column_stack((-at(x)[1],np.ones(35)))},
                    {"type":"eq","fun":lambda x:x[:-1]@x[:-1]-1,"jac":lambda x:np.r_[2*x[:-1],0]}]
            grad = np.r_[np.zeros(2*d),1.]
            r = minimize(lambda x:x[-1],np.r_[best[1],best[0]**2],method="SLSQP",jac=lambda x:grad,
                         constraints=cons,options={"ftol":1e-13,"maxiter":250})
            v = np.sqrt(self.evaluate(r.x[:-1])[0].max())
            if v < best[0]:
                best = v,r.x[:-1].copy()
                if observe:
                    observe(*best)
        return best

    def build(self,y):
        v = (y[:self.d]+1j*y[self.d:])/np.linalg.norm(y)
        state = sum(v[i]*col for i,col in columns(self.s,self.x,self.z,[1]*len(self.s)))
        return (state / np.linalg.norm(state)).reshape(D)


def score(state):
    return P.metrics(state.reshape(D))["max_err"]


def control():
    sys.path.insert(0,str(ROOT/"notes"/"aletheia"/"36426e0b-0034-4477-afa5-8711502fdc9b"))
    env = {k:os.environ.get(k) for k in ("MKL_NUM_THREADS","OMP_NUM_THREADS","OPENBLAS_NUM_THREADS")}
    import model
    for key,val in env.items():
        if val is None:
            os.environ.pop(key,None)
        else:
            os.environ[key] = val
    state = model.encode(model.vals())
    s = [a+(b<<16) for a,b,_ in model.GENS]
    signs = [int((1j**((h+(a&b).bit_count())%4)).real) for a,b,h in model.GENS]
    e = Encoded(s)
    v = np.empty(e.d,complex)
    for i,col in columns(s,e.x,e.z,signs):
        v[i] = np.vdot(col,state)
    assert abs(np.linalg.norm(v)-1)<1e-12
    y = np.r_[v.real,v.imag]
    enc = np.sqrt(e.evaluate(y)[0].max())
    full = score(state)
    assert abs(enc-C)<1e-8 and abs(enc-full)<1e-10
    opt,_ = e.search(np.random.default_rng(1303),1,True,y)
    assert abs(opt-C)<1e-8
    logging.info("reference encoded %.16g optimized %.16g engine %.16g",enc,opt,full)
    return s


def equivalent(a,b):
    """Exact colored graph isomorphism: a generating shell plus local Pauli geometry."""
    if len(a)!=len(b) or fingerprint(a)!=fingerprint(b):
        return False
    if set(span(a)) == set(span(b)):
        return True
    import networkx as nx
    def graph(s):
        words = np.array(span(s),np.uint32)
        wt = WT[supports(words)]
        for w in range(5,9):
            subset = words[(wt>0)&(wt<=w)].tolist()
            if 32-len(kernel(subset,0xffffffff)) == len(s):
                break
        g = nx.Graph()
        for j in range(8):
            g.add_node(('s',j),color=0)
            for l in range(1,16):
                g.add_node((j,l),color=1)
                g.add_edge(('s',j),(j,l))
                for t in range(1,l):
                    if (((l&3)&(t>>2)).bit_count()+((t&3)&(l>>2)).bit_count())%2:
                        g.add_edge((j,t),(j,l))
        for n in subset:
            g.add_node(n,color=2)
            for j in range(8):
                l = ((n>>(2*j))&3) + 4*((n>>(16+2*j))&3)
                if l:
                    g.add_edge(n,(j,l))
        return g
    return nx.is_isomorphic(graph(a),graph(b),node_match=lambda x,y:x["color"]==y["color"])


def atomic(path,data):
    tmp = path.with_suffix(".partial")
    with tmp.open("wb") as f:
        if path.suffix==".npy":
            np.save(f,data)
        else:
            f.write(json.dumps(data,indent=2).encode())
    os.replace(tmp,path)


