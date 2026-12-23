"""Referee's independent re-implementation of the backward cap sieve (C2).

Differences from caps.py: the remainder rho = Z - (a q + b) is enclosed by rigorous
interval arithmetic on a subdivision of z in [0, 1/Q] (monotone split of positive and
negative coefficients), the h-grid is enumerated via explicit residues of q mod n*d,
and the upper bound on h uses h < (a q + b - f B rho)/(f B + 1).
Usage: py -X utf8 indep_sieve.py L Q depth parity
"""
from fractions import Fraction as F
from math import floor, ceil, lcm
from sys import argv

PIECES = 16


def padd(p, r, s=1):
    n = max(len(p), len(r))
    p = p + [F(0)] * (n - len(p)); r = r + [F(0)] * (n - len(r))
    return [x + s * y for x, y in zip(p, r)]


def pmul(p, r):
    o = [F(0)] * (len(p) + len(r) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(r):
            o[i + j] += x * y
    return o


def prange(p, lo, hi):
    """Rigorous range of polynomial p on [lo,hi] subset of [0,inf)."""
    pos = [c if c > 0 else F(0) for c in p]
    neg = [-c if c < 0 else F(0) for c in p]
    ev = lambda c, z: sum(x * z ** i for i, x in enumerate(c))
    return ev(pos, lo) - ev(neg, hi), ev(pos, hi) - ev(neg, lo)


def decompose(P, R, t):
    """Z = P/(zR) = a q + b + rho(z), rho enclosed on (0,t]."""
    # P/R = c0 + c1 z + ..., 1/z = q + 2 - z
    c0 = P[0] / R[0]
    c1 = ((P[1] if len(P) > 1 else 0) - c0 * (R[1] if len(R) > 1 else 0)) / R[0]
    a, b = c0, 2 * c0 + c1
    # numerator of rho*z*R : P - a(1-2z+z^2)R - b z R
    Nn = padd(padd(P, pmul([a, -2 * a, a], R), -1), pmul([F(0), b], R), -1)
    assert Nn[0] == 0 and Nn[1] == 0, Nn[:2]
    num = Nn[1:]  # rho = num/R  (num = N/z, num(0)=0)
    lo_all, hi_all = None, None
    for k in range(PIECES):
        z0, z1 = t * k / PIECES, t * (k + 1) / PIECES
        nl, nh = prange(num, z0, z1)
        dl, dh = prange(R, z0, z1)
        assert dl > 0 or dh < 0, "denominator may vanish"
        cands = [nl / dl, nl / dh, nh / dl, nh / dh]
        l, h = min(cands), max(cands)
        lo_all = l if lo_all is None else min(lo_all, l)
        hi_all = h if hi_all is None else max(hi_all, h)
    return a, b, lo_all, hi_all


def hvalues(a, b, s, n, lo, hi):
    """All (h, s', n') with h in [lo,hi] and a q + b - h integral for q = s' mod n'."""
    d = (a * n).denominator
    out = []
    for k in range(d):
        s1 = s + k * n
        base = a * s1 + b
        fr = base - floor(base)
        for m in range(ceil(lo - fr), floor(hi - fr) + 1):
            out.append((fr + m, s1 % (n * d), n * d))
    return out


def run(L, Q, depth, par):
    t = F(1, Q)
    BQ = F(Q) / L - 2
    assert BQ > 0
    surv, ends = [], []

    def visit(P, R, s, n, path):
        a, b, rl, rh = decompose(P, R, t)
        assert a > 0
        if len(path) == depth:
            surv.append((s, n, path))
            return
        for f in ([1, 2] if len(path) >= 2 else [1]):
            lo = BQ / (f * BQ + 1) - rh
            sup_lin = max(a * L / f, (a * Q + b) / (f * BQ + 1))
            hi = sup_lin - min(rl, 0)
            if not path:
                lo = max(lo, F(2))
            for h, s1, n1 in hvalues(a, b, s, n, lo, hi):
                Fp = [a, b - h - 2 * a, a]  # z*(a q + b - h)
                Pc = pmul(Fp, R)
                Rc = padd(P, Pc, -1)
                assert Rc[0] == 0
                Rc = Rc[1:]
                if f == 1:
                    visit(Pc, Rc, s1, n1, path + (h,))
                else:
                    A, C, el, eu = decompose(Pc, Rc, t)
                    # need odd integer 2b1+1 in (A q + C + el, A q + C + eu + 1/(B+1))
                    dd = (A * n1).denominator
                    for k in range(2 * dd):
                        s2 = s1 + k * n1
                        n2 = 2 * dd * n1
                        base = A * s2 + C
                        # on q = s2 mod n2, A q + C = base + (even integer) since A*n2 = 2*num
                        assert (A * n2) % 2 == 0
                        q0 = Q + (s2 - Q) % n2
                        _, _, el0, eu0 = decompose(Pc, Rc, F(1, q0))
                        B0 = F(q0) / L - 2
                        # Z2 = 2b1+1 - 1/(x2+1), 0 < 1/(x2+1) < 1/(B+1); Z2 = Aq+C+rho
                        wlo, whi = el0, eu0 + 1 / (B0 + 1)
                        ok = False
                        for o in range(floor(base + wlo) - 1, ceil(base + whi) + 2):
                            if o % 2 == 1 and wlo <= o - base <= whi:
                                ok = True
                        if ok:
                            ends.append((s2 % n2, n2, path + (h, 'end')))

    visit([F(1), F(-1)], [F(1)], par % 2, 2, ())
    return surv, ends


if __name__ == '__main__':
    L, Q, depth, par = F(argv[1]), int(argv[2]), int(argv[3]), int(argv[4])
    surv, ends = run(L, Q, depth, par)
    for s, n, p in surv:
        print('interior', s, n, [str(x) for x in p])
    for s, n, p in ends:
        print('endpoint', s, n, [str(x) for x in p])
    print('survivors:', len(surv), 'endpoints:', len(ends))
