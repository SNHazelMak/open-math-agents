"""Team analytic r10 -- projected ideal columns pi(E * m) in the invariant (n,n) zero sector, exact integers.

Job:  py analysis/team_analytic_r10_columns.py n j     (j = index of generator-orbit representative)
Saves analysis/r10_cols/cols_n{n}_g{j}.npz: CSC integer matrix (rows = sorted zero-sector orbit keys
of Parts(n).zero_sector_orbits(), columns = distinct primitive projected columns pi(26*E_rep*m) for
ALL (n-2,n-2) monomial multipliers m with total charge zero).
Following conference_9 (analytic step 5): one generator per orbit of the label action
(m,d,e) -> (c m, s d + b m/2, s e + b m/2) suffices, keeping all multipliers, since
pi(gE . m) = pi(E . g^{-1} m).  Coordinates = sums of coefficients over each monomial orbit.
"""
import os, sys, time
os.environ.setdefault("OMP_NUM_THREADS", "4")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from math import gcd
from itertools import product
from functools import reduce
import numpy as np
import scipy.sparse as sp
from team_analytic_r9_common import GENS
from team_analytic_r10_orbits import Parts

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "r10_cols")


def generator_representatives():
    seen = set(); reps = []
    for (m, d, e), poly in GENS:
        if (m, d, e) in seen:
            continue
        orbit = {((c * m) % 5, (s * d + 3 * b * m) % 5, (s * e + 3 * b * m) % 5)
                 for c, s, b in product(range(1, 5), range(1, 5), range(5))}
        assert not seen.intersection(orbit)
        seen.update(orbit)
        reps.append(((m, d, e), poly, len(orbit)))
    assert len(seen) == len(GENS)
    return reps


def gen_arrays(poly):
    keys = list(poly.keys())
    TP = np.array([[v for v in k if v < 25] for k in keys], dtype=np.int64)
    TQ = np.array([[v - 25 for v in k if v >= 25] for k in keys], dtype=np.int64)
    co = []
    for v in poly.values():
        assert (v * 26).denominator == 1
        co.append(int(v * 26))
    return TP, TQ, np.array(co, dtype=np.int64)


def chvec(P, tup):
    k, x = divmod(np.asarray(tup), 5)
    rows = np.array([(k == r).sum() for r in range(5)])
    return rows, int(x.sum()) % 5, int((x * x).sum()) % 5, int((k * x).sum()) % 5


def multiplier_pairs(Pm, TP0, TQ0):
    """all (a',b') in Parts(n-2)^2 with ch(a')+ch(TP0) = ch(b')+ch(TQ0)."""
    rp, a1, b1, c1 = chvec(Pm, TP0); rq, a2, b2, c2 = chvec(Pm, TQ0)
    k, x = np.divmod(Pm.tup, 5)
    rows = np.stack([(k == r).sum(1) for r in range(5)], 1)
    chi = np.stack([x.sum(1) % 5, (x * x).sum(1) % 5, (k * x).sum(1) % 5], 1)
    A, B = [], []
    for key, idx in Pm.cls.items():
        i0 = idx[0]
        need_rows = rows[i0] + rp - rq
        if np.any(need_rows < 0):
            continue
        need_chi = [(chi[i0, 0] + a1 - a2) % 5, (chi[i0, 1] + b1 - b2) % 5, (chi[i0, 2] + c1 - c2) % 5]
        nk = (((need_rows @ (7 ** np.arange(5))) * 5 + need_chi[0]) * 5 + need_chi[1]) * 5 + need_chi[2]
        jdx = Pm.cls.get(int(nk))
        if jdx is None:
            continue
        A.append(np.repeat(idx, len(jdx))); B.append(np.tile(jdx, len(idx)))
    return np.concatenate(A), np.concatenate(B)


def build(n, j, P=None, Pm=None, zkeys=None, chunk=20000, verbose=True):
    t0 = time.time()
    P = P or Parts(n); Pm = Pm or Parts(n - 2)
    zkeys = P.zero_sector_orbits() if zkeys is None else zkeys
    (lab, poly, osize) = generator_representatives()[j]
    TP, TQ, co = gen_arrays(poly)
    ma, mb = multiplier_pairs(Pm, TP[0], TQ[0])
    t = len(co); nm = len(ma)
    seen = {}; cols = []
    for s0 in range(0, nm, chunk):
        sa, sb = ma[s0:s0 + chunk], mb[s0:s0 + chunk]; k = len(sa)
        psi = np.concatenate([np.repeat(Pm.tup[sa], t, axis=0), np.tile(TP, (k, 1))], axis=1)
        phi = np.concatenate([np.repeat(Pm.tup[sb], t, axis=0), np.tile(TQ, (k, 1))], axis=1)
        keys = P.canon(psi, phi)
        r = np.searchsorted(zkeys, keys); assert np.all(zkeys[r] == keys)
        M = sp.coo_matrix((np.tile(co, k), (r, np.repeat(np.arange(k), t))), shape=(len(zkeys), k)).tocsc()
        M.sum_duplicates(); M.eliminate_zeros()
        for c in range(k):
            lo, hi = M.indptr[c], M.indptr[c + 1]
            if lo == hi:
                continue
            ind = M.indices[lo:hi].astype(np.int64); dat = M.data[lo:hi].astype(np.int64)
            g = reduce(gcd, np.abs(dat).tolist())
            dat = dat // g
            if dat[0] < 0:
                dat = -dat
            h = ind.tobytes() + dat.tobytes()
            if h not in seen:
                seen[h] = len(cols); cols.append((ind, dat))
    if verbose:
        print(f"n={n} rep {j} label {lab} (orbit {osize}, {t} terms): {nm} multipliers -> "
              f"{len(cols)} distinct nonzero primitive columns ({time.time() - t0:.1f}s)", flush=True)
    return lab, nm, cols


def to_csc(cols, nrows):
    indptr = np.cumsum([0] + [len(c[0]) for c in cols])
    ind = np.concatenate([c[0] for c in cols]) if cols else np.zeros(0, np.int64)
    dat = np.concatenate([c[1] for c in cols]) if cols else np.zeros(0, np.int64)
    return sp.csc_matrix((dat, ind, indptr), shape=(nrows, len(cols)))


if __name__ == "__main__":
    n, j = int(sys.argv[1]), int(sys.argv[2])
    os.makedirs(OUT, exist_ok=True)
    P = Parts(n); z = P.zero_sector_orbits()
    lab, nm, cols = build(n, j, P=P, zkeys=z)
    M = to_csc(cols, len(z))
    sp.save_npz(os.path.join(OUT, f"cols_n{n}_g{j}.npz"), M)
    print("max |coef| =", int(abs(M.data).max()) if M.nnz else 0, " nnz =", M.nnz)
