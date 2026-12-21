import argparse
import itertools
import json
import os
import sys
import time
from collections import Counter
from pathlib import Path

import numpy as np
from scipy.optimize import minimize
from scipy.sparse import csr_matrix
from scipy.special import logsumexp

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from engine.core import Problem

P = Problem(8, 4)
D = np.array(list(itertools.product(range(4), repeat=4)), dtype=np.int16)
X = np.indices(P.shape, dtype=np.int16).reshape(8, -1).T
Q = np.array([1, 1j, -1, -1j])
POW = np.array([64, 16, 4, 1])
R = np.random.default_rng(446008)
CUT = np.array(P.cuts)
EDGES = np.triu_indices(8, 1)


def describe(a):
    maps = (D @ a[CUT[:, 0, :, None], CUT[:, 1, None, :]]) % 4
    labels = maps @ POW
    sizes = np.sum(labels == 0, axis=1)
    return sizes, labels


def graph():
    a = np.zeros((8, 8), dtype=np.int16)
    for step in range(90):
        b = a.copy()
        if step == 0:
            b[EDGES] = R.integers(4, size=28)
            b += b.T.copy()
        else:
            i, j = R.choice(8, 2, replace=False)
            b[i, j] = b[j, i] = (b[i, j] + R.integers(1, 4)) % 4
        s, table = describe(b)
        cost = s.sum() + 2 * s.max()
        if step == 0 or cost < prev or R.random() < np.exp(min(0, (prev-cost)/2)):
            a, prev = b, cost
        if step == 0 or cost < best:
            out, best = (b, s, table), cost
    return out


def partitions(a, s, table):
    labs = np.empty((2, 35, 256), np.int16)
    for k, (left, right) in enumerate(P.cuts):
        for side, image in enumerate(((D @ a[np.ix_(right,left)] % 4) @ POW, table[k])):
            lab = labs[side, k]
            lab.fill(-1)
            im = D[np.unique(image)]
            for h in range(256):
                if lab[h] < 0:
                    lab[((D[h] + im) % 4) @ POW] = h
    return labs


def signatures(w, labs):
    ix = (w[:, CUT] @ POW)
    return labs[np.arange(2)[None,None,:],np.arange(35)[None,:,None],ix]


def heuristic(w, labs, s):
    # Equal logical moduli, independent random phases: expected per-cut squared defect.
    sig = signatures(w, labs)
    eq = (sig[:, None] == sig[None, :]).sum(axis=(0, 1))
    return s*(eq.sum(axis=1)-len(w))/len(w)**2 - 1


def choose(fam, labs, s, bad):
    if fam == 'A':
        rank = int(R.choice([2, 2, 3]))
        two = int(rank < 3 and R.integers(2))
        coeff = np.array(list(itertools.product(*([range(4)]*rank + [range(2)]*two))))
        best = np.inf
        for _ in range(12):
            residual = bad
            gen = []
            for h in range(rank+two):
                trials = R.integers(4,size=(96,8)) * (2 if h == rank else 1)
                keep = (trials @ residual.T)%4 == 0
                pick = keep.sum(axis=1).argmin()
                gen.append(trials[pick])
                residual = residual[keep[pick]]
            w = (coeff @ gen) % 4
            if len(np.unique(w, axis=0)) < len(w):
                continue
            err = heuristic(w, labs, s)
            cost = 4*len(residual) + err.max()+0.45*err.mean()
            if cost < best:
                out, best = w, cost
        return out if best < np.inf else None
    m = int(R.choice([5, 7, 9, 13, 17]))
    w = np.zeros((1, 8), dtype=np.int16)
    sig = signatures(w, labs)
    counts = np.ones(35)
    for i in range(1, m):
        pool = R.integers(4, size=(64,8))
        scores = signatures(pool, labs)
        new = counts + 1 + 2*(scores[:,None] == sig).sum(axis=(1,3))
        err = s * new/(i+1)**2 - 1
        cost = err.max(axis=1)+0.4*err.mean(axis=1)
        cost[(pool[:,None] == w).all(axis=2).any(axis=1)] = np.inf
        j = cost.argmin()
        counts = new[j]
        w = np.vstack((w,pool[j]))
        sig = np.concatenate((sig,scores[j:j+1]))
    return w


def encoder(a, w, c):
    # Fourier sum avoids constructing 32 full graph vectors.
    f = np.zeros(P.shape, complex)
    f[tuple(w.T)] = c
    phase = Q[((X @ np.triu(a, 1)*X).sum(axis=1) % 4)]
    return (np.fft.ifftn(f).reshape(-1)*256*phase).reshape(P.shape)


def system(a, w, table):
    m = len(w)
    diff = (w[:,None] - w[None,:]).reshape(-1,8) % 4
    unique, inverse = np.unique(diff, axis=0, return_inverse=True)
    inverse = inverse.ravel()
    groups = [np.flatnonzero(inverse == i) for i in range(len(unique))]
    rr, cc, vv, cutids = [], [], [], []
    row = 0
    for k,(left,right) in enumerate(P.cuts):
        # A Pauli on the left induces d=b-Ax. For each d the admissible x
        # are an affine kernel. Each row is a quadratic form in c.
        targets = (-unique[:, right] % 4) @ POW
        for t, u in zip(*np.where(targets[:,None] == table[k])):
            if not np.any(unique[t]) and u == 0:
                continue
            idx = groups[t]
            rr.extend([row]*len(idx))
            cc.extend(idx)
            vv.extend(Q[(-w[idx % m][:,left] @ D[u])%4])
            cutids.append(k)
            row += 1
    M = csr_matrix((vv,(rr,cc)),shape=(row,m*m))
    H = M.conj().T.tocsr()
    ids = np.asarray(cutids,dtype=int)

    def objective(v, tau):
        norm = np.linalg.norm(v)
        z = (v[:m]+1j*v[m:])/norm
        r = M @ (z.conj()[:,None]*z).ravel()
        loss = np.bincount(ids, weights=abs(r)**2, minlength=35)
        lse = logsumexp(loss/tau)
        wt = np.exp(loss/tau-lse)
        h = (H @ (wt[ids]*r)).reshape(m,m)
        g = 2*(h.conj() + h.T) @ z
        g -= z*np.vdot(z,g).real
        return tau*lse, np.r_[g.real,g.imag]/norm
    return objective


def low_words(a):
    bad = []
    for left,right in list(P.cuts)+[(r,l) for l,r in P.cuts]:
        ker = D[np.all((D @ a[np.ix_(left,right)]) % 4 == 0,axis=1)][1:]
        for u in ker:
            v = np.zeros(8,np.int16)
            v[left] = u
            bad.append(tuple(v))
    return np.array(sorted(set(bad)),dtype=np.int16).reshape(-1,8)


def atomic(state):
    with (HERE/'candidate.tmp').open('wb') as f:
        np.save(f,state)
    os.replace(HERE/'candidate.tmp',HERE/'best_state.npy')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--seconds',type=int,default=7140)
    args = parser.parse_args()
    start = time.monotonic()
    fp = (HERE/'progress.jsonl').open('a', buffering=1)
    def log(**fields):
        fp.write(json.dumps(dict(elapsed=round(time.monotonic()-start,2),**fields))+'\n')
    best = np.inf
    for p in (ROOT/'evo'/'best_state.npy', HERE.parent/'shared_best.npy'):
        if p.exists():
            ref = np.load(p, allow_pickle=False).reshape(P.shape)
            ref /= np.linalg.norm(ref)
            val = P.metrics(ref)['max_err']
            if val < best:
                best, reference = val, ref
    atomic(reference)
    record = best
    log(event='start',record=record,seed=446008,seconds=args.seconds)
    counters = {f:Counter() for f in 'AB'}
    hist = {f:Counter() for f in 'AB'}
    durations = dict(A=0., B=0.)
    turn = 0
    while time.monotonic()-start < args.seconds:
        t = time.monotonic()
        fam = min(durations,key=durations.get)
        a,s,table = graph()
        # A connected odd-edge graph prohibits binary quadratic phases in the
        # fixed digit frame. In particular at most nine binary stabilizer bits
        # can fix its full-support graph vector (see notebook).
        seen = {0}
        for _ in range(8):
            seen.update(np.where((a[list(seen)]%2).any(axis=0))[0].tolist())
        counts = counters[fam]
        counts['graphs_proposed'] += 90
        if len(seen) == 8:
            labs = partitions(a,s,table)
            bad = low_words(a)
            w = choose(fam,labs,s,bad)
            if w is not None:
                counts['codes'] += 1
                low = int(np.all((bad @ w.T)%4 == 0,axis=1).sum())
                counts[f'low_{low}'] += 1
                obj = system(a,w,table)
                achieved = np.inf
                for restart in range(2):
                    v = R.normal(size=2*len(w))
                    for tau in (.08,.012,.001):
                        v = minimize(obj,v,args=(tau,),method='L-BFGS-B',jac=True,
                                     options=dict(maxiter=45,ftol=1e-12)).x
                    z = v[:len(w)]+1j*v[len(w):]
                    z /= np.linalg.norm(z)
                    state = encoder(a,w,z)
                    state /= np.linalg.norm(state)
                    if np.count_nonzero(abs(state)>1e-12) <= 1024:
                        counts['sparse_skipped'] += 1
                        continue
                    val = P.metrics(state)['max_err']
                    achieved = min(val,achieved)
                    counts['engine_endpoints'] += 1
                    if val < best:
                        atomic(state)
                        best = val
                        log(event='improvement',family=fam,score=val,a=a.tolist(),words=w.tolist())
                    if abs(val-record)<1e-8:
                        phase = Q[((X @ np.triu(a,1)*X).sum(axis=1)%4)]
                        coords = np.fft.fftn(reference*phase.conj().reshape(P.shape))[tuple(w.T)]/256
                        log(event='tie',code_projection_reference=float(np.vdot(coords,coords).real),
                            fidelity=float(abs(np.vdot(reference,state))**2),equivalence='unresolved; no novelty claimed')
                if np.isfinite(achieved):
                    hist[fam][str(int(np.floor(achieved/.05)))] += 1
                log(event='code',family=fam,k=len(w),low=low,engine_best=achieved if np.isfinite(achieved) else None)
        durations[fam] += time.monotonic()-t
        turn += 1
        log(event='summary',turn=turn,wall=durations,counts=counters,hist_floor_score_div_005=hist,best=best)


if __name__ == '__main__':
    main()
