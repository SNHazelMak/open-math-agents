"""Referee: genuine rational-radicand Blazys orbits that reach a least constant q-tail.

For a nondecreasing word (b_1..b_L), b_L = t < q, the backward orbit from alpha_q is a genuine
floor orbit; x_0 = a(1+1/x_1) is a pure square root iff Tr(1/x_1) = -2, which fixes q.  Any
a <= b_1 gives a genuine orbit of sqrt(k), k rational.  On every such tail we test the
necessary consequences stated in C5, C6, C7 and C10 (Step 1), using exact arithmetic."""
from fractions import Fraction as F
from math import gcd, isqrt, lcm
from collections import Counter
import sys

from orbit_check import Fld, array


def q_of(word):
    A, B, C, D = 1, 0, 0, 1
    for b in word:  # M = prod [[b,b],[1,0]]
        A, B, C, D = A*b + B*1, A*b, C*b + D, C*b
    num = 2*B*(B + D)
    den = 2*A*C - B*C - A*D + 2*A*A - 2*A*B
    if den <= 0 or num % den:
        return None
    return num//den


def words(L, N):
    def rec(prefix, lo):
        if len(prefix) == L:
            yield tuple(prefix)
            return
        for b in range(lo, N+1):
            prefix.append(b)
            yield from rec(prefix, b)
            prefix.pop()
    yield from rec([], 1)


def F_poly(e, X):
    f0, f1 = 0, 1
    for _ in range(e):
        f0, f1 = f1, (X+2)*f1 - f0
    return f0, f1  # F_e, F_{e+1}


def analyse(word, q, a, cnt, bad):
    L = len(word)
    t = word[-1]
    if not q > t:
        return
    bs = [a] + list(word) + [q, q]
    # x_1 from backward orbit, then k
    T = q*(q+4)
    # sqrt(k) = a (1 + 1/x_1) = c S; compute via field Q(S)
    fS = Fld(T)
    x = (F(q, 2), F(1, 2))  # alpha
    for b in reversed(word):
        x = fS.mul((F(b), F(0)), fS.add((F(1), F(0)), fS.inv(x)))
    x0 = fS.mul((F(a), F(0)), fS.add((F(1), F(0)), fS.inv(x)))
    assert x0[0] == 0, (word, q)
    k = x0[1]**2*T
    f = Fld(k)
    sg = 1/x0[1]  # S = sg * r
    W, U, P, Ep = array(f, bs, q, sg, -2, 2*L+4, L)
    # verify digits are the genuine floors
    xr = (F(0), F(1))
    for i, b in enumerate(bs[:L+2]):
        assert f.floor(xr) == b, (word, q, a, i)
        xr = f.mul((F(b), F(0)), f.inv((xr[0]-b, xr[1])))
    Q = q+2
    g, z = q - t, q - t + 1
    d = word[-2]
    v = word[-3] if L >= 3 else a
    h = t - d*z
    cnt['tails'] += 1
    # C5 (all branches)
    if not (h > 0 and (v+1)*h < t):
        bad.append(('C5 ineq', word, q, a))
    # unit / nonunit
    VL, BL, AL = W[L], W[L-1], W[L-2]
    def rowH(i):
        xi = (F(0), F(1))
        # s_i via x_i
        xx = (F(0), F(1))
        for b in bs[:i]:
            xx = f.mul((F(b), F(0)), f.inv((xx[0]-b, xx[1])))
        s_i = (Q - sg*xx[0]/xx[1])/2
        return lcm(W[i][0].denominator, s_i.denominator), s_i
    HL, sL = rowH(L)
    HL1, sL1 = rowH(L-1)
    assert sL == 1 and sL1 == z
    e = next((n for n in range(0, 2*L+3) if VL[n] == 1 and VL[n+1] == 1), None)
    if e is not None:
        cnt['unit e=%d' % e] += 1
        if L >= 4:
            H2 = rowH(L-2)[0]
            h0 = AL[0].denominator
            Fe, Fe1 = F_poly(e, g)
            if H2 != t//gcd(t, d*g):
                bad.append(('C5 H', word, q, a))
            if h0 != H2//gcd(H2, Fe1):
                bad.append(('C5 h0', word, q, a))
            if not v+1 < g*h0*Fe1:
                bad.append(('C5 bound', word, q, a))
            if e == 2 and not v+1 < h0*g*(g+3):
                bad.append(('C5 e2', word, q, a))
        return
    cnt['nonunit L=%d' % L] += 1
    ell = next(n for n in range(0, 2*L+3) if VL[n+1] < 1)
    assert VL[ell+1] < 1 and BL[ell] >= 1  # contact column
    if ell >= 2*(L-1):
        bad.append(('C10 ell bound', word, q, a))
    H = HL
    w = H*VL[ell+1]
    mu = H*(VL[ell]-VL[ell+1])/q
    lam = w - mu
    J, B = BL[ell], BL[ell+1]
    assert H*H == w*w + q*mu*lam and J*H == w + g*mu and B*H == w + t*lam and H == B*mu + J*lam
    assert w.denominator == 1 and 1 <= w < H or H == 1 and False
    if gcd(H, int(w)) != 1:
        bad.append(('gcd(H,w)', word, q, a))
    s = lam.denominator
    l, u = lam.numerator, (mu*s)
    assert u.denominator == 1
    u = int(u)
    if gcd(u, l) != 1:
        bad.append(('gcd(u,l)', word, q, a))
    if q % (s*s):
        bad.append(('s^2|q', word, q, a))
    cnt['J=1' if J == 1 else ('J>1' if J > 1 else 'J<1')] += 1
    if J == 1:
        # beta_{L-2} = E^ell : W_{L-2,ell} == 1 and W_{L-2,ell-1} == s_{L-2}
        if AL[ell] != 1:
            bad.append(('C6 J=1 boundary', word, q, a))
    # C10 step 1 identities
    if L >= 4:
        C0, A0, B0, V0 = W[L-3][0], W[L-2][0], W[L-1][0], W[L][0]
        Pd = lcm(C0.denominator, A0.denominator, B0.denominator)
        if V0 != B0 + d*(B0 + A0 + (A0 - C0)/v):
            bad.append(('C10 V0', word, q, a))
        if (Pd*v) % H:
            bad.append(('C10 H|Pv', word, q, a))
        if not B0 > v:
            bad.append(('C10 B0>v', word, q, a))
        bden = B0.denominator
        if any(BL[n].denominator != bden for n in BL):
            bad.append(('C10 den B_n', word, q, a))
        j = J.numerator if J.denominator == bden else J*bden
        j = int(j)
        if J != 1 and (j*j - bden*bden) % u:
            bad.append(('C10 u|j^2-b^2', word, q, a))
        if J*BL[ell-1] != z + (z*z - J*J)*F(u, l):
            bad.append(('C10 JB_{l-1}', word, q, a))
        if J != 1 and J < 1 and (bden*bden*z*z - j*j) % l:
            bad.append(('C10 l|..', word, q, a))
        if J > 1 and not lam < 2*Pd/J:
            bad.append(('C10 lam<2P/J', word, q, a))
    # C6 hypotheses
    if HL1 == 1 and H <= d:
        cnt['C6 hyp'] += 1
        if J > 1:
            cnt['C6 hyp J>1'] += 1
            if not (s > J and g % s == 0 and t % s == 0 and g >= d+2):
                bad.append(('C6 J>1 concl', word, q, a))
    # C7
    if L == 5:
        p, m, vv, dd, tt = word
        if (2*p*vv) % m == 0:
            cnt['C7 m|2pv nonunit'] += 1
            if not (HL1 == 1 and v % H == 0):
                bad.append(('C7 H', word, q, a))
            if not (ell == 1 and J > 1):
                cnt['C7 violated (needs p>=3?) p=%d' % p] += 1
                if p >= 3:
                    bad.append(('C7 concl', word, q, a, ell, J))


if __name__ == '__main__':
    cnt, bad = Counter(), []
    plan = [(int(sys.argv[i]), int(sys.argv[i+1])) for i in range(1, len(sys.argv), 2)]
    for L, N in plan:
        nw = 0
        for word in words(L, N):
            q = q_of(word)
            if q is None or q <= word[-1]:
                continue
            nw += 1
            for a in sorted({1, word[0]}):
                analyse(word, q, a, cnt, bad)
        print('L', L, 'N', N, 'tail words', nw)
    print(dict(cnt))
    print('violations:', len(bad))
    for x in bad[:40]:
        print(x)
