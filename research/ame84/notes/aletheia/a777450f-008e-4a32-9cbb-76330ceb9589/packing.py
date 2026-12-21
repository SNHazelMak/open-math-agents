"""Symmetrized subspace-incidence Grams for a section of the physical Pauli cubic SDP."""
import gzip
import json
import os
import sys
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

for var in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[var] = "1"
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
PRIOR = HERE.parent / "882ce4b8-508f-4f13-a6be-705e65039ac0"
sys.path.insert(0, str(PRIOR))
import cert_verify as cv
import numpy as np

G, FAMILY = 0x4444, 1 << 16
ALL = np.arange(2*FAMILY, dtype=np.int32)


def parity(x):
    return sum((x >> s) & 1 for s in (0, 4, 8, 12)) % 2


def bracket(x, y):
    return ((x >> 16) * parity(y) + (y >> 16) * parity(x)) % 2


def digits(x):
    return tuple((x >> s) & 15 for s in (0, 4, 8, 12))


def build():
    data = json.loads(gzip.decompress((PRIOR / "extended_primal.json.gz").read_bytes()))
    table, den, key, ix = cv.decode_primal(data["primal"])
    ids = ix[3]
    buckets = {}
    cls = np.full(len(ALL), -1, dtype=int)
    weights, sizes = [], []
    for w in range(2*FAMILY):
        if w & 4:
            continue
        fam = w >> 16
        xs = digits(w)
        val = Q(table[key(cv.physical("G" if fam else "L", xs))], den)
        if not w or not val:
            continue
        def hist(z):
            return tuple(sorted(ids[(a ^ (4*fam)) ^ z, a ^ z] for a in xs))
        j = (fam, min(hist(0), hist(4)))
        if j not in buckets:
            buckets[j] = len(weights)
            weights.append(val)
            sizes.append(0)
        k = buckets[j]
        assert weights[k] == val
        cls[w] = k
        sizes[k] += 1
    return cls, weights, sizes


def hull(gens):
    vs = [0]
    for g in gens:
        assert g not in vs and all(not bracket(g,h) for h in vs)
        vs += [x ^ g for x in vs]
    return vs[1:]


def find(cls, weights, sizes, tries=2000):
    from scipy.optimize import linprog
    from sympy import Matrix

    n = len(sizes)
    mass = [q*s for q,s in zip(weights,sizes)]
    rng = np.random.default_rng(34993)
    profiles = {}
    cand0 = np.where(cls >= 0)[0].astype(np.int32)
    for i in range(n):
        x = int(cand0[cls[cand0] == i][0])
        profiles[tuple(int(j == i) for j in range(n))] = [x]
    L = np.where(cls >= 0, 0, -1)
    for t in range(tries):
        # Favor orbit classes that the preceding packing leaves expensive.
        if t % 100 == 0:
            A = np.array(list(profiles)).T
            sol = linprog(np.ones(A.shape[1]), A_eq=A, b_eq=list(map(float,mass)),
                          bounds=(0,None),method="highs-ds",options={"threads": 1})
            assert sol.success
            print("sampling",t,"profiles",len(profiles),"cost",round(sol.fun,8),flush=True)
            if sol.fun <= 1 + 1e-10:
                break
            dual = sol.eqlin.marginals
        active = cand0.copy()
        gens = []
        span = np.array([0], dtype=np.int32)
        hist = np.zeros(n, dtype=int)
        while len(active):
            pool = active[rng.integers(len(active),size=12)] if t % 4 else active[rng.integers(len(active),size=1)]
            score = dual[cls[span[None,:] ^ pool[:,None]]].sum(1)
            g = int(pool[np.argmax(score)])
            tail = span ^ g
            hist += np.bincount(cls[tail], minlength=n)
            gens.append(g)
            profiles.setdefault(tuple(hist.tolist()),gens.copy())
            span = np.r_[span,tail]
            L[active] = 1
            ix = active[(L[active ^ g] == 1) & (bracket(g,active) == 0)]
            L[active] = 0
            active = ix
    A = np.array(list(profiles)).T
    sol = linprog(np.ones(A.shape[1]), A_eq=A, b_eq=list(map(float,mass)), bounds=(0,None),
                  method="highs-ds", options={"threads": 1})
    assert sol.success
    keep = np.flatnonzero(sol.x > 1e-10)
    vals, params = Matrix(A[:,keep].tolist()).gauss_jordan_solve(Matrix(mass))
    assert not params.rows
    p = [(list(profiles.values())[k],Q(v)) for k,v in zip(keep,vals,strict=True)]
    print("final globally averaged packing cost",sum(v for _,v in p), float(sum(v for _,v in p)))
    return p


def check(cls, weights, sizes, p):
    n = len(weights)
    mass = [Q(0)]*n
    for gens, v in p:
        assert v > 0 and any(g & FAMILY for g in gens)
        for x in hull(gens):
            assert cls[x] >= 0
            mass[cls[x]] += v
    assert mass == [v*s for v,s in zip(weights,sizes)]
    tot = sum(v for _,v in p)
    print("orbit count",n,"non-anchor positive classes by label",sum(sizes),"atom counts by dimension",
          dict(sorted(Counter(len(g) for g,_ in p).items())))
    print("total mass",tot, "unused",1-tot, "cost",float(tot))
    assert tot == 1
    print("every atom meets the G coset: all L-minus-G restricted projector rows vanish")
    rs = [x for x in range(2*FAMILY) if not x & 4]
    def word(x):
        return cv.physical("G" if x >> 16 else "L", digits(x))
    def turn(x):
        a,b,c,d = digits(x)
        f = x >> 16
        xx = (c ^ (4*f)) | ((d ^ (4*f)) << 4) | (a << 8) | (b << 12) | (f << 16)
        return xx ^ G if xx & 4 else xx
    for x in rs:
        u, v = word(x), word(turn(x))
        rot = tuple(u[i] for i in [3,0,1,2,7,4,5,6])
        assert rot == v or rot == tuple(z ^ 4 for z in v)
        assert turn(turn(x)) == x and cls[x] == cls[turn(x)]
    for ids in (rs, [x for x in rs if not x or cls[x] >= 0]):
        f = sum(x == turn(x) for x in ids)
        print("quotient order, fixed, turn +/- multiplicities:", len(ids), f, (len(ids)+f)//2, (len(ids)-f)//2)
    return tot


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    cls, weights, sizes = build()
    path = HERE / "packing.json"
    if "--find" in sys.argv:
        p = find(cls,weights,sizes)
    else:
        p = [(g,Q(v)) for g,v in json.loads(path.read_text())]
    assert check(cls,weights,sizes,p) <= 1
    if "--find" in sys.argv:
        path.write_text(json.dumps([[g,str(v)] for g,v in p],indent=1)+"\n")
    print("PASS")
