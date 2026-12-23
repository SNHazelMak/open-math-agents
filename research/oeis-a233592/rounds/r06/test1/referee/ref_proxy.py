"""Referee: independent checks of C1, C3, C4, C5 identities on the r05 scaled proxy records."""
import json
import random
import sys
from fractions import Fraction as F
from math import gcd, prod
from pathlib import Path
import sympy as sp

random.seed(7)
ROOT = Path(__file__).resolve().parents[3] / "r05" / "D-lowerbound-data"


def mat(I):
    x, y, P, Q = 1, 0, 1, 1
    for d in I:
        x, y, P, Q = d*x+y, d*x, d*P+Q, d*P
    return x, y, P, Q


def nu(x, l):
    if x == 0:
        return 10**9
    x = abs(x); e = 0
    while x % l == 0:
        x //= l; e += 1
    return e


def small_primes(n, bound=3000):
    out = []
    n = abs(n)
    for l in sp.primerange(2, bound):
        if n % l == 0:
            out.append(l)
    return out


def sqfree_part(C):
    sign = -1 if C < 0 else 1
    f = sp.factorint(abs(C))
    c = sign*prod(l for l, e in f.items() if e % 2)
    return c


def run(L, sample):
    recs = json.loads((ROOT / f"data-{L}.json").read_text(encoding="utf-8"))["lengths"][str(L)]["records"]
    recs = random.sample(recs, min(sample, len(recs)))
    st = dict(n=0, c3prime=0, c4prime=0, c4shift=0)
    for r in recs:
        a, j, u, dg, z, q = r["a_min"], r["j"], r["u"], r["digits"], r["z"], r["q"]
        if L % 2:
            I, H, B, v, K = dg[:L-2], j, 0, u, a*a
        else:
            I, H, B, v, K = dg[1:L-2], a, dg[0], 1, j*j*u*dg[0]**2
        s = dg[L-2]
        X, Y, P, Q = mat(I)
        p = prod(I)
        S, W = s*P+Q, s*X+Y
        assert z*P == H*p and 0 < z < H
        lam = F(H*(B*P+X), P)
        assert F(K, v) == lam*(lam*S+2*z)/S
        N, h = lam.numerator, lam.denominator
        N0 = N - H*B*h
        assert gcd(N0, h) == 1 and P % h == 0 and Q % h == 0
        assert N0*P == H*X*h and N0*Q == (H*Y-z)*h
        D = K*h*h - v*N*N
        assert D > 0 and D*S == 2*v*z*N*h and (2*v*z*N) % D == 0
        # C3 (1) at every prime of h
        for l in sp.primefactors(h):
            Lp, Z, T, J, dl = nu(h, l), nu(z, l), nu(P//h, l), nu(H, l), (1 if l == 2 else 0)
            assert nu(D, l) == nu(v, l)
            assert nu(S, l) == dl+Z+Lp
            assert nu(H*Y+z, l) >= min(T, dl+Z+Lp+min(J, Lp-1))
            st["c3prime"] += 1
        # C3 (2)
        G0 = H*gcd(X, Y)
        M = G0//gcd(G0, z)
        assert z % gcd(gcd(H*X, H*Y), Q) == 0 and gcd(h, M) == 1
        # C4 congruences and specialization
        assert (D + 2*v*N*N0) % M == 0
        assert ((K - v*H*H*B*B)*h*h + v*N0*N0) % M == 0
        # C4 general shifts
        for _ in range(6):
            t = random.randint(1, 6)
            rr = random.randint(-30, 30)
            if gcd(rr, t) != 1:
                continue
            R = t*H*(B*P+X) - rr*P
            T = t*H*(B*Q+Y) - rr*Q
            G = gcd(R, T)
            C = v*(t*t*K - v*rr*rr)
            assert C != 0 and G > 0
            J = t*N - rr*h
            U = (t*t*K - v*rr*rr)*h*h + v*J*J
            assert U == t*t*D + 2*v*t*N*J and t*D*(s*R+T) == z*U
            st["c4shift"] += 1
            for l in small_primes(G):
                if l == 2:
                    continue
                e = nu(C, l)
                unit = (C // l**e) % l
                bad = (e % 2 == 1) or pow((-unit) % l, (l-1)//2, l) != 1
                if bad:
                    nb = e//2
                    assert nu(G, l) <= nu(z, l) + min(nu(z, l), nb), (L, r, t, rr, l)
                    st["c4prime"] += 1
        # C5: q D = 4 v N^2, (q+4) D = 4 K h^2, D | 4 v K, D = -2 v N0^2 mod H*
        assert q*D == 4*v*N*N and (q+4)*D == 4*K*h*h and (4*v*K) % D == 0
        Hs = H//gcd(H, z)
        assert (D + 2*v*N0*N0) % Hs == 0 and (D + v*N0*N0) % h == 0
        st["n"] += 1
    print("L", L, st, flush=True)


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
    for L in range(5, 11):
        run(L, n)
