"""Exact endpoint, proxy and one-sided spacing checks for round 6."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import gcd, prod
from pathlib import Path
import json
import sys


def matrix(word):
    x, y, P, Q = 1, 0, 1, 1
    for d in word:
        x, y, P, Q = d*x+y, d*x, d*P+Q, d*P
    return x, y, P, Q


def local(word, H, z):
    x, y, P, Q = matrix(word)
    h = P // gcd(P, H*x)
    assert P*z == prod(word)*H and gcd(P, Q) % h == 0
    G = H*gcd(x, y)
    M = G // gcd(G, z)
    if z % gcd(G, Q) or gcd(M, h) != 1:
        return False
    if (H*y+z) % gcd(h, P//h):
        return False
    return True


def proxies():
    root = Path(__file__).resolve().parents[2] / "r05" / "D-lowerbound-data"
    for L in range(5, 11):
        data = json.loads((root / f"data-{L}.json").read_text(encoding="utf-8"))
        count = 0
        for r in data["lengths"][str(L)]["records"]:
            a, j, u, digits = r["a_min"], r["j"], r["u"], r["digits"]
            if L % 2:
                I, H, B, v, K = digits[:L-2], j, 0, u, a*a
            else:
                I, H, B, v, K = digits[1:L-2], a, digits[0], 1, j*j*u*digits[0]**2
            x, y, P, Q = matrix(I)
            S = digits[L-2]*P+Q
            W = digits[L-2]*x+y
            z = r["z"]
            assert 0 < z < H and r["H"] == H and local(I, H, z)
            assert K*P*P*S == v*H*H*(B*P+x)*((B*S+W)*P+prod(I))
            N, h = Fraction(H*(B*P+x), P).as_integer_ratio()
            D = K*h*h - v*N*N
            assert D > 0 and D*S == 2*v*z*N*h
            if L <= 6:
                assert z % I[1] == 0
            G = H*gcd(x, y)
            M = G // gcd(G, z)
            assert (D+2*v*N*(N-H*B*h)) % M == 0
            assert ((K-v*(H*B)**2)*h*h+v*(N-H*B*h)**2) % M == 0
            if count < 500:
                for shift, t in ((0, 1), (1, 2), (H*B, 1), (H*(B+1), 1), (N, h)):
                    J = t*N-shift*h
                    R = t*H*(B*P+x)-shift*P
                    T = t*H*(B*Q+y)-shift*Q
                    C = v*(t*t*K-v*shift**2)
                    U = (t*t*K-v*shift**2)*h*h+v*J*J
                    assert t*D*(digits[L-2]*R+T) == z*U
                    assert J*Q == (T-t*z)*h and J*P == R*h
                    G = gcd(R, T)
                    for prime in (3, 5, 7, 11, 13, 17, 19):
                        if G % prime:
                            continue
                        def val(w):
                            assert w
                            e = 0
                            while not w % prime:
                                e += 1
                                w //= prime
                            return e
                        e = val(C)
                        if e % 2 or pow(-(C//prime**e), (prime-1)//2, prime) != 1:
                            assert val(G) <= val(z) + min(val(z), e//2)
            count += 1
        print("proxy", L, count)


def generate(n, cap):
    """Only the first n-1 digits are bounded. The last is solved for."""
    for prefix in combinations_with_replacement(range(2, cap+1), n-1):
        x, y, P, Q = matrix(prefix)
        p, m, c = prod(prefix), prefix[-1], prefix[0]
        loss = P-p
        low_den = loss*m+Q
        for f in range(1, min(c, n)):
            lo = (f*p*m+low_den-1) // low_den
            hi = min(c-f, (f*p-1)//loss)
            for z in range(lo, hi+1):
                g, rem = divmod(z*Q, f*p-z*loss)
                if rem == 0:
                    assert g >= m
                    yield prefix+(g,), z+f, z


def spacing(n, cap):
    ct = Counter()
    best = None
    for I, H, z in generate(n, cap):
        x, y, P, Q = matrix(I)
        h = P // gcd(H*x, P)
        N0 = H*x*h//P
        assert z*P == H*prod(I) and gcd(N0, h) == 1
        S0 = I[-1]*P+Q
        ct["prefix"] += 1
        ok = local(I, H, z)
        if ok:
            ct["local"] += 1
        oddmax = min((I[0]**2-1)//(H*H), (n*n-1)//((H-z)**2))
        for B, v in ([(b, 1) for b in range(H, I[0]+1)] +
                     [(0, u) for u in range(2, oddmax+1)]):
            kind = "even" if B else "odd"
            ct[kind] += 1
            N = N0 + B*H*h
            lhs = ((-v*N*N-1) % (h*h) + 1)*S0
            rhs = 2*v*z*N*h
            if lhs <= rhs:
                ct["violation"] += 1
                print("violation", I, H, z, B, v, lhs, rhs)
            if ((-v*N0*N0-1) % h + 1)*S0 <= rhs:
                ct["mod_h"] += 1
                if ok:
                    ct["local_mod_h"] += 1
            if best is None or lhs*best[1] < rhs*best[0]:
                best = lhs, rhs, I, H, z, B, v
    print("spacing", n, cap, dict(ct), "closest", best, flush=True)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        proxies()
        for box in ((5, 55), (7, 23), (9, 15)):
            spacing(*box)
    else:
        spacing(*map(int, sys.argv[1:]))
