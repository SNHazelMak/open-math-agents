"""Exhaustive enumeration of rho=2 nodes in the backward Blazys tree (exact integer arithmetic).

Word w = (b_1..b_m, t), m = L-1 >= 1, nondecreasing, t = b_L, forced tail q > t.
Fold matrix (A B; C D) = (1 0; 1 1) * prod (b b; 1 0) over the prefix b_1..b_m.
F = tA + 2B, G = tC + 2D, W = t(AD+BC) + 2BD, q = 2 A C t^2 / W (must be an integer > t).
z^2 = (1 + 1/x_1)^2 = CG/(AF), R = 1/(z^2-1) = num/den, x_1 = R + sqrt(R^2+R).
(ii) <=> delta^2 z^2 < (delta+1)^2, delta = least a with num(R) | a^2.
Completeness in t: W | H G0^2 with H = 2AC, G0 = 2BD (divisor enumeration).

usage: python rho2enum.py L cap [tag]   (prefix digits b_1<=...<=b_m<=cap)
"""
import sys, json
from fractions import Fraction as Fr
from math import gcd, isqrt
from functools import lru_cache
from itertools import combinations_with_replacement
import sympy


def mat(prefix):
    A, B, C, D = 1, 0, 1, 1
    for x in prefix:
        A, B, C, D = A * x + B, A * x, C * x + D, C * x
    return A, B, C, D


@lru_cache(maxsize=1 << 22)
def fac(n):
    return tuple(sorted(sympy.factorint(n).items()))


def merge(*fs):
    out = {}
    for f, e in fs:
        for p, k in f:
            out[p] = out.get(p, 0) + e * k
    return out


def divisors_from(fd):
    ds = [1]
    for p, k in fd.items():
        nd = []
        pk = 1
        for _ in range(k + 1):
            nd.extend(d * pk for d in ds)
            pk *= p
        ds = nd
    return ds


def tails(prefix):
    A, B, C, D = mat(prefix)
    Ap, Bp, Cp, Dp = mat(prefix[:-1])
    bn = prefix[-1]
    E = A * D + B * C
    G0 = 2 * B * D
    H = 2 * A * C
    assert B == bn * Ap and D == bn * Cp
    if H <= E:
        return []
    tmin = max(bn, G0 // (H - E) + 1)
    fd = merge((fac(2), 3), (fac(A), 1), (fac(C), 1), (fac(bn), 4), (fac(Ap), 2), (fac(Cp), 2))
    out = []
    Wmin = tmin * E + G0
    for W in divisors_from(fd):
        if W < Wmin or (W - G0) % E:
            continue
        t = (W - G0) // E
        num = 2 * t * t * A * C
        if num % W:
            continue
        q = num // W
        if q > t:
            out.append((t, q, A, B, C, D))
    return sorted(out)


def minimal_a(n):
    a = 1
    for p, k in fac(n):
        a *= p ** ((k + 1) // 2)
    return a


def lpf(n):
    f = fac(n)
    return f[-1][0] if f else 1


# ---------- independent check in Q(sqrt Dq): pairs (x,y) = x + y*sqrt(Dq) ----------
def direct_R(word, q):
    Dq = q * q + 4 * q
    x, y = Fr(q, 2), Fr(1, 2)  # alpha
    for b in reversed(word):
        nrm = x * x - y * y * Dq
        ix, iy = x / nrm, -y / nrm
        x, y = b * (1 + ix), b * iy
    # x_1 = x + y sqrt(Dq); check Tr(1/x_1) = -2, floors
    nrm = x * x - y * y * Dq
    assert 2 * x / nrm == -2, (word, q)
    return x, y


def floor_q(x, y, Dq):
    m = x.denominator * y.denominator
    X, Y = int(x * m), int(y * m)
    s = isqrt(Y * Y * Dq)
    return (X + s) // m  # y>0 here


def check_digits(word, q):
    Dq = q * q + 4 * q
    x, y = direct_R(word, q)
    for b in word:
        assert floor_q(x, y, Dq) == b, (word, q)
        a0 = x - b
        nrm = a0 * a0 - y * y * Dq
        x, y = b * a0 / nrm, -b * y / nrm
    assert (x, y) == (Fr(q, 2), Fr(1, 2))


def analyse(prefix, t, q, A, B, C, D):
    F = t * A + 2 * B
    G = t * C + 2 * D
    z2 = Fr(C * G, A * F)
    R = 1 / (z2 - 1)
    n, d = R.numerator, R.denominator
    delta = minimal_a(n)
    ii = delta * delta * (n + d) < (delta + 1) ** 2 * n
    return dict(w=list(prefix) + [t], q=q, R=R, n=n, d=d, delta=delta, ii=ii, P=lpf(n))


def main():
    L = int(sys.argv[1]); cap = int(sys.argv[2]); tag = sys.argv[3] if len(sys.argv) > 3 else ''
    m = L - 1
    recs = []
    nchk = 0
    for pre in combinations_with_replacement(range(1, cap + 1), m):
        for (t, q, A, B, C, D) in tails(list(pre)):
            r = analyse(pre, t, q, A, B, C, D)
            if nchk < 400:  # independent verification on a sample
                x, y = direct_R(r['w'], q)
                assert x == r['R'], (r['w'], q, x, r['R'])
                check_digits(r['w'], q)
                nchk += 1
            recs.append(r)
    b1ge2 = [r for r in recs if r['w'][0] >= 2]
    viol_ii = [r for r in recs if r['ii']]
    viol_H5 = [r for r in b1ge2 if r['n'] <= r['w'][0] ** 2]
    viol_den = [r for r in b1ge2 if r['d'] < 2 * r['w'][0]]
    viol_delta = [r for r in recs if r['delta'] <= r['w'][0]]
    viol_H10 = [r for r in recs if r['P'] <= 2 * r['R']]
    viol_H10b = [r for r in recs if r['P'] <= r['w'][0]]
    print(f'L={L} cap={cap} nodes={len(recs)} (b1>=2: {len(b1ge2)}) verified={nchk}')
    print(' (ii) holds:', len(viol_ii), [(r['w'], r['q']) for r in viol_ii[:5]])
    print(' n<=b1^2 (b1>=2):', len(viol_H5), [(r['w'], r['q'], str(r['R'])) for r in viol_H5[:5]])
    print(' d<2b1 (b1>=2):', len(viol_den), [(r['w'], r['q'], str(r['R'])) for r in viol_den[:5]])
    print(' delta<=b1:', len(viol_delta), [(r['w'], r['q'], str(r['R'])) for r in viol_delta[:8]])
    print(' lpf(n)<=2R:', len(viol_H10), [(r['w'], r['q'], str(r['R'])) for r in viol_H10[:8]])
    print(' lpf(n)<=b1:', len(viol_H10b), [(r['w'], r['q'], str(r['R'])) for r in viol_H10b[:8]])
    if b1ge2:
        rs = sorted(b1ge2, key=lambda r: Fr(r['n'], r['w'][0] ** 2))
        print(' min n/b1^2:', [(str(Fr(r['n'], r['w'][0] ** 2)), r['w'], r['q'], str(r['R'])) for r in rs[:6]])
        rs = sorted(b1ge2, key=lambda r: Fr(r['delta'], r['w'][0]))
        print(' min delta/b1:', [(str(Fr(r['delta'], r['w'][0])), r['w'], r['q'], str(r['R'])) for r in rs[:6]])
        rs = sorted(recs, key=lambda r: Fr(r['P'], 1) / r['R'])
        print(' min lpf(n)/R:', [(str(Fr(r['P'], 1) / r['R']), r['w'], r['q'], str(r['R'])) for r in rs[:6]])
    json.dump([(r['w'], r['q'], str(r['R'])) for r in recs], open(f'nodes_L{L}_{cap}{tag}.json', 'w'))


if __name__ == '__main__':
    main()
