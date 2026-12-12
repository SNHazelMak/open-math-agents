"""Round c13-stab-moments, script 2: EXACT identification of the commutant values and evaluation of the
Round 9/10 exact pseudomoment functional on them.

Part A (exact, integer arithmetic in Z[w], w = e^{2 pi i/5}): single-qudit operator identities
   (A1) sum_{w in F_5^2} R_w^{(x)3}                         = 5 r(T_1)   with T_1 in class 1 of Sigma_{3,3} (anti-identity)
   (A2) sum_{z1+z2+z3=0} D_{z1} (x) D_{z2} (x) D_{z3}        = 25 r(T_1)  (same T_1)
   (A3) sum_{w} R_w^{(x)4}                                  = 5 r(T_3)   T_3 in class 3 of Sigma_{4,4}
   (A4) sum_z D_z (x) D_z (x) D_{-z} (x) D_{-z}              = 5 r(T_3')  T_3' in class 3
   (A5) sum_z D_z (x) D_{2z} (x) D_{3z} (x) D_{4z}           = 5 r(T_4)   T_4 in class 4 (code type)
   (A6) sum_z D_z (x) D_z (x) D_z (x) D_{2z}                 = 5 r(T_2)   T_2 in class 2
   where D_{a,b} = w^{3ab} X^a Z^b, R_{(a,b)}|x> = w^{2b(a-x)}|2a-x>, r(T) = sum_{(x,y) in T} |x><y|.
   An element sum_e c_e w^e of Z[w] (c in Z^5) equals the integer n iff c_0 - n = c_1 = ... = c_4.
   Since D_z, R_w and R(T) = r(T)^{(x)2} all factorise over the two qudits, (A1)-(A6) give for psi in C^5 (x) C^5
     M3 := <R(T_1)> = (1/25) sum_w t_w^3 = (1/625) sum_{z1+z2+z3=0} d(z1)d(z2)d(z3),
     P   = <R(T_3)> = (1/25) sum_w t_w^4 = (1/25) sum_z |d(z)|^4,
     C  := <R(T_4)> = (1/25) sum_z d(z)d(2z)d(3z)d(4z) = (1/25) sum_z |d(z)|^2 |d(2z)|^2,
     Y  := <R(T_2)> = (1/25) sum_z d(z)^3 d(2z),            d(z) = <psi|D_z|psi>, z in F_5^4.
Part B (exact over Q(sqrt5)): the Round 9/10 normalized pseudomoment F (analysis/team_sdp_r9_candidate.json.gz,
   orbit lookup analysis/team_sdp_r7_orbits.py; F(c_{z1}...c_{z6}) = y[orbit of pinned normal form] * 26^{-#pinned pairs})
   evaluated on N^3 M3, N^2 Y, N^2 P, N^2 C (N = c_0 = tr rho).
Run (from research/two-ququint-sre):  py analysis/aletheia_c13-stab-moments_identify.py
"""
import gzip
import importlib.util
import itertools
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
p = 5
spec = importlib.util.spec_from_file_location("c13c", "analysis/aletheia_c13-stab-moments_commutant.py")
c13c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c13c)

Z2 = list(itertools.product(range(p), repeat=2))


def idx(xs):
    k = 0
    for x in xs:
        k = k * p + (x % p)
    return k


def accumulate(t, terms):
    """terms: iterable of (map x-vector -> (y-vector, exponent)) functions; returns counts[row, col, e]."""
    n = p ** t
    cnt = np.zeros((n, n, p), dtype=np.int64)
    xs = list(itertools.product(range(p), repeat=t))
    for f in terms:
        for x in xs:
            y, e = f(x)
            cnt[idx(y), idx(x), e % p] += 1
    return cnt


def D_tensor(zs):
    def f(x):
        y = tuple(x[i] + zs[i][0] for i in range(len(zs)))
        e = sum(3 * a * b + b * xi for (a, b), xi in zip(zs, x))
        return y, e
    return f


def R_tensor(w, t):
    a, b = w

    def f(x):
        return tuple(2 * a - xi for xi in x), sum(2 * b * (a - xi) for xi in x)
    return f


def as_integer_matrix(cnt, scale):
    """Return the integer matrix M with cnt == scale * M in Z[w] (exactly), or None."""
    base = cnt[:, :, 1]
    if not (np.all(cnt[:, :, 1:] == base[:, :, None])):
        return None
    m = cnt[:, :, 0] - base
    if np.any(m % scale):
        return None
    return m // scale


def T_of(m, t):
    rows, cols = np.nonzero(m)
    if not np.all(m[rows, cols] == 1):
        return None
    xs = list(itertools.product(range(p), repeat=t))
    return tuple(sorted(xs[r] + xs[c] for r, c in zip(rows, cols)))


def part_a():
    print("== Part A: exact operator identities (single qudit, Z[w]) ==")
    res = {}
    for t in (3, 4):
        Ts = c13c.sigma(t)
        cls, reps = c13c.double_cosets(Ts, t)
        index = {T: k for k, T in enumerate(Ts)}
        res[t] = (Ts, cls, index)
    checks = [
        ("A1", 3, 5, [R_tensor(w, 3) for w in Z2]),
        ("A2", 3, 25, [D_tensor([z1, z2, ((-z1[0] - z2[0]) % p, (-z1[1] - z2[1]) % p)]) for z1 in Z2 for z2 in Z2]),
        ("A3", 4, 5, [R_tensor(w, 4) for w in Z2]),
        ("A4", 4, 5, [D_tensor([z, z, ((-z[0]) % p, (-z[1]) % p), ((-z[0]) % p, (-z[1]) % p)]) for z in Z2]),
        ("A5", 4, 5, [D_tensor([tuple(k * c % p for c in z) for k in (1, 2, 3, 4)]) for z in Z2]),
        ("A6", 4, 5, [D_tensor([z, z, z, tuple(2 * c % p for c in z)]) for z in Z2]),
    ]
    out = {}
    for name, t, scale, terms in checks:
        m = as_integer_matrix(accumulate(t, terms), scale)
        assert m is not None, name
        T = T_of(m, t)
        assert T is not None, name
        Ts, cls, index = res[t]
        assert T in index, name
        c = cls[index[T]]
        out[name] = c
        print(f"  {name}: sum = {scale} r(T) exactly, T in Sigma_{{{t},{t}}}, double-coset class {c}")
    assert out == {"A1": 1, "A2": 1, "A3": 3, "A4": 3, "A5": 4, "A6": 2}
    print("  => class values: t=3 class1 = M3; t=4 class1 = M3 (R(O3+1) = R(O3) (x) I), class2 = Y, class3 = P, class4 = C")


def part_b():
    print("== Part B: exact pseudomoment F (Round 9/10 witness) on the class values ==")
    from analysis.team_sdp_r7_orbits import Orbits
    from analysis.team_sdp_r7_gram import P as LAB
    orbit = Orbits()
    w = json.loads(gzip.decompress(Path("analysis/team_sdp_r9_candidate.json.gz").read_bytes()))
    aa, bb, den = w["rational"], w["radical"], w["denominator"]
    assert aa[0] == den and bb[0] == 0
    code = {tuple(v): k for k, v in enumerate(LAB.tolist())}
    pts = list(itertools.product(range(p), repeat=4))

    def lab(z):
        return code[tuple(c % p for c in z)]

    def F(rows):
        rows = np.array(rows, dtype=np.int16)
        ids, n = orbit.pinned(rows)
        acc = {}
        for i, k in zip(ids.tolist(), n.tolist()):
            acc[(i, k)] = acc.get((i, k), 0) + 1
        ra, rb = Fraction(0), Fraction(0)
        for (i, k), c in acc.items():
            f = Fraction(c, den * 26 ** k)
            ra += f * aa[i]
            rb += f * bb[i]
        return ra, rb  # value = ra + rb sqrt5

    def show(name, v):
        a, b = v
        print(f"  F({name}) = {a} + ({b}) sqrt5  ~= {float(a) + float(b) * 5 ** 0.5:.12f}")
        return v

    zero = lab((0, 0, 0, 0))
    vP = F([[lab(z), lab(z), lab([-c for c in z]), lab([-c for c in z]), zero, zero] for z in pts])
    vP = (vP[0] / 25, vP[1] / 25)
    show("N^2 P", vP)
    assert vP == (Fraction(1, 13), 0)
    vC = F([[lab(z), lab([2 * c for c in z]), lab([3 * c for c in z]), lab([4 * c for c in z]), zero, zero] for z in pts])
    vC = show("N^2 C", (vC[0] / 25, vC[1] / 25))
    vY = F([[lab(z), lab(z), lab(z), lab([2 * c for c in z]), zero, zero] for z in pts])
    vY = show("N^2 Y", (vY[0] / 25, vY[1] / 25))
    rows = [[lab(z1), lab(z2), lab([-a - b for a, b in zip(z1, z2)]), zero, zero, zero] for z1 in pts for z2 in pts]
    vM = F(rows)
    vM = show("N^3 M3", (vM[0] / 625, vM[1] / 625))
    return vM, vY


def main():
    t0 = time.process_time()
    part_a()
    print(f"Part A CPU {time.process_time()-t0:.1f}s")
    part_b()
    print(f"total CPU {time.process_time()-t0:.1f}s")


if __name__ == "__main__":
    main()
