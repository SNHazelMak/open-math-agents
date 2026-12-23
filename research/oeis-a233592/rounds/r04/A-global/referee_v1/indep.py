# Referee independent exact check of A-global round 4 claims C1-C7.
# Elements of Q(sqrt k) are pairs (u, v) meaning u + v*sqrt(k), with Fraction entries.
import json
import sys
from collections import Counter
from fractions import Fraction as Fr
from math import gcd, isqrt
from pathlib import Path

from sympy import factorint

cnt = Counter()


class Q:
    def __init__(self, k):
        self.k = k

    def m(self, x, y):
        return (x[0]*y[0] + self.k*x[1]*y[1], x[0]*y[1] + x[1]*y[0])

    def n(self, x):
        return x[0]*x[0] - self.k*x[1]*x[1]

    def c(self, x):
        return (x[0], -x[1])

    def inv(self, x):
        nn = self.n(x)
        return (x[0]/nn, -x[1]/nn)

    def d(self, x, y):
        return self.m(x, self.inv(y))

    def fl(self, x):
        u, v = Fr(x[0]), Fr(x[1])
        D = u.denominator*v.denominator
        U, V = int(u*D), int(v*D)
        assert V > 0
        return (U + isqrt(V*V*self.k))//D


def ad(x, y):
    return (x[0]+y[0], x[1]+y[1])


def sc(x, s):
    return (x[0]*s, x[1]*s)


def vp(x, p):
    x = Fr(x)
    if x == 0:
        return 10**9
    v, a, b = 0, x.numerator, x.denominator
    while a % p == 0:
        a //= p
        v += 1
    while b % p == 0:
        b //= p
        v -= 1
    return v


def sqpart(n):
    j, u = 1, 1
    for p, e in factorint(n).items():
        j *= int(p)**(int(e)//2)
        u *= int(p)**(int(e) % 2)
    return j, u


def run(k, digits, L=None, qtail=None, steps=24):
    """digits: forced digits (None -> floors). Returns lists."""
    F = Q(k)
    r = (Fr(0), Fr(1))
    xs, ds, Us = [r], [], [(Fr(1), Fr(0))]
    nsteps = steps if digits is None else len(digits) + 3
    for i in range(nsteps):
        x = xs[-1]
        if digits is None:
            b = F.fl(x)
        else:
            b = digits[i] if i < len(digits) else qtail
        ds.append(b)
        if i == 0:
            Us.append((Fr(b), Fr(1)))
        else:
            Us.append(ad(sc(Us[-1], b), sc(Us[-2], ds[i-1])))
        xs.append(F.d((Fr(b), Fr(0)), ad(x, (Fr(-b), Fr(0)))))
    return F, xs, ds, Us


def beta(F, U, i):
    return sc(F.d(U, F.c(U)), (-1)**i)


def checks_at(F, xs, ds, Us, L, formal, tag, kint, a_actual=None):
    """L = index of last pretail digit t=b_L; alpha = (q/t) x_L."""
    k = F.k
    x = xs[L]
    t = 2*x[0]
    nx = F.n(x)
    q = -t*t/nx
    alpha = sc(x, q/t)
    one = (Fr(1), Fr(0))
    eps = ad(one, alpha)
    S = ad(sc(alpha, 2), (-q, Fr(0)))
    assert S[0] == 0
    M = q/S[1]           # r q / S with r=(0,1)
    if not formal:
        assert t == ds[L] and q == ds[L+1]
    # C1
    prod = one
    for h in (range(1, L+2) if not formal or L == 22 else []):
        yh = sc(F.c(xs[h]), -1)
        prod = F.m(prod, F.d(xs[h], yh))
        assert prod == beta(F, Us[h], h), (tag, h)
    eta = beta(F, Us[L-1], L-1)
    assert F.m(eta, eps) == beta(F, Us[L], L)
    if not formal:
        assert F.m(F.m(eta, eps), eps) == beta(F, Us[L+1], L+1)
    a = ds[0]
    A, C = Us[L]
    B, D = sc(Us[L-1], ds[L-1])
    P = 1
    for h in range(L):
        P *= ds[h]
    assert A*D - B*C == (-1)**L*P
    Y = 2*B*D/(t*P)
    etaf = ad((Fr(A*D+B*C, P) - Y*q, Fr(0)), sc(alpha, Y))
    assert etaf == eta
    assert F.n(eta) == 1
    # C2
    assert M*(C*t+2*D) == t*A and M*(A*t+2*B) == t*k*C
    assert 2*M*P == t*abs(F.n(Us[L]))
    cnt[tag, 'C1C2'] += 1
    # C5 factorisations
    if L < 2:
        return eta, eps, q, t, M, P, A, B, C, D
    s = (-1)**(L-1)
    lhs = F.m(Us[L], ad(eps, one))
    r1 = sc(F.m(eps, ad(eta, (Fr(-s), Fr(0)))), Fr(P, 1)/D)
    r2 = sc(F.m(F.m(eps, ad(eta, (Fr(s), Fr(0)))), (Fr(0), Fr(1))), Fr(P, 1)/B)
    assert lhs == r1 == r2
    cnt[tag, 'C5fact'] += 1
    # C6
    if kint:
        n_, d_ = M.numerator, M.denominator
        J = Y.denominator
        A1, C1 = Us[L-1]
        A1, C1 = int(A1), int(C1)
        g1 = gcd(A1, C1)
        g2 = gcd(int(A), int(C))
        G = gcd(C1//g1, int(C)//g2)
        H = gcd(A1//g1, int(A)//g2)
        W = G*H//gcd(H, k)
        assert gcd(d_, J)*gcd(d_, W) == d_, (tag, k, L)
        for p, e in smallfac(d_, formal).items():
            l = vp(k, p)
            dl = vp(C1, p) - vp(A1, p)
            assert vp(gcd(d_, W), p) == min(e, max(0, dl, -l-dl))
        cnt[tag, 'C6'] += 1
        if d_ > 1:
            cnt[tag, 'C6 d>1'] += 1
    return eta, eps, q, t, M, P, A, B, C, D


def smallfac(n, formal):
    if not formal:
        return factorint(n)
    out = {}
    for p in [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            out[p] = e
    return out


def unit_power(F, eta, eps):
    if eta[1] != 0 and (Fr(eta[0]).denominator != 1 or eta[1].denominator > 1):
        pass
    h, v = 0, (Fr(1), Fr(0))
    while v[0] < eta[0] and h < 60:
        v = F.m(v, eps)
        h += 1
    return h if v == eta else None


def tail_checks(F, xs, ds, Us, L, tag, genuine):
    k = F.k
    eta, eps, q, t, M, P, A, B, C, D = checks_at(F, xs, ds, Us, L, False, tag, True)
    q = int(q)
    # alpha coefficient Y integral <=> unit branch
    h = unit_power(F, eta, eps)
    if L < 2:
        cnt[tag, 'L<2 h', h] += 1
        return
    if h is None:
        cnt[tag, 'nonunit'] += 1
        return
    cnt[tag, 'h', h] += 1
    d_ = M.denominator
    kd = 1
    for p in factorint(d_):
        kd *= p**vp(k, p)
    # C3
    for i in range(L-1, len(Us)):
        Ai, Ci = int(Us[i][0]), int(Us[i][1])
        if (h+L-1) % 2 == 0:
            assert Ci % d_ == 0
        else:
            assert Ai % (d_*kd) == 0
    if d_ > 1:
        cnt[tag, 'C3 d>1'] += 1
    # C5
    j, u = sqpart(k)
    s = (-1)**(L-1)
    e = 0 if s == (-1)**h else 1
    one = (Fr(1), Fr(0))
    epsh = one
    for _ in range(h):
        epsh = F.m(epsh, eps)
    V = F.d(F.m(eps, ad(epsh, (Fr(-(-1)**h), Fr(0)))), ad(eps, one))
    Rh = 2*epsh[0]
    Dh = (Rh - 2*(-1)**h)/(q+4)
    assert Dh.denominator == 1 and abs(F.n(V)) == Dh
    a = ds[0]
    if e == 0:
        H, z, I = a, Fr(P, 1)/D, range(2, L-1)
        assert Us[L] == sc(V, z)
        trV = 2*V[0]
    else:
        H, z, I = j, Fr(j*P, 1)/B, range(1, L-1)
        # U_L = z sqrt(u) V ; sqrt u = r/j
        assert Us[L] == sc(F.m((Fr(0), Fr(1, j)), V), z)
        trV = 2*V[0]
    assert (u**e*Dh) % (z.denominator**2) == 0
    assert (z*trV/(2*H)).denominator == 1
    Jz = z.denominator
    f = Jz*H - z.numerator
    if L >= 4:
        assert 1 <= f < Jz*H*sum(Fr(1, ds[i]) for i in I)
        cnt[tag, 'C5 f'] += 1
    if h == 1 and L >= 4:
        assert Jz == 1
        X = q+2
        assert (z*X) % (2*H) == 0 and (f*X) % H == 0
        for p, v in factorint(H).items():
            if p > 2 and (u % p == 0 or pow(-u % p, (p-1)//2, p) != 1):
                assert f % p**v == 0
        cnt[tag, 'C4'] += 1
    if h == 2 and e == 0:
        assert Dh == q and trV == q*(q+3)
        cnt[tag, 'h2 e0'] += 1


def main():
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 10000
    hits = Counter()
    for k in range(2, K+1):
        if isqrt(k)**2 == k:
            continue
        F, xs, ds, Us = run(k, None)
        fixed = None
        for i in range(len(ds)):
            x = xs[i]
            b = ds[i]
            if F.m(x, x) == sc(ad(x, (Fr(1), Fr(0))), b):
                fixed = i
                break
        hits[fixed] += 1
        for L in range(2, 23):
            checks_at(F, xs, ds, Us, L, True, 'formal', True)
        if fixed is not None:
            tail_checks(F, xs, ds, Us, fixed-1, 'real', True)
    print('fixed-index histogram', sorted(hits.items(), key=lambda z: (z[0] is None, z[0])))
    path = Path(__file__).resolve().parents[3] / 'r01' / 'D-compute' / 'mining.json'
    recs = json.loads(path.read_text(encoding='utf-8'))['mining']['records']
    for rec in recs:
        X = Fr(rec['X'])
        a = rec['a_min']
        kk = a*a*(1+1/X)
        assert kk.denominator == 1
        kk = kk.numerator
        digs = [a] + rec['digits']
        L = len(digs) - 1
        F, xs, ds, Us = run(kk, digs, qtail=rec['q'])
        alpha_check = xs[L+1]
        q = rec['q']
        assert F.m(alpha_check, alpha_check) == sc(ad(alpha_check, (Fr(1), Fr(0))), q)
        tail_checks(F, xs, ds, Us, L, 'scaled', False)
        if Fr(q*q, 1) and True:
            pass
    for key in sorted(cnt, key=str):
        print(key, cnt[key])


if __name__ == '__main__':
    main()
