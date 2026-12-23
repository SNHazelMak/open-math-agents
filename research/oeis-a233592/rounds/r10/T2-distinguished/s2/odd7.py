"""Odd length L = 7, distinguished branch: exhaustive Egyptian enumeration + exact completion.

Word (a, c, d, e, b, w, s); inner list I = (c, d, e, b, w) = w_1..w_5; k = u H^2, u > 1 squarefree,
a = isqrt(k), non-good (k - a^2 does not divide 2a^2), z = H - f, u f^2 < 25 (NB13).
Egyptian condition (NB19 C1): z P(I) = H prod(I), inner digits strictly increasing, c >= a+1.
Integer parametrisation of the last two digits (P_j path continuants, pi_j products):
    U = H pi_3 - z P_3 > 0,  (U b - z e P_2)(U w - z P_3) = z^2 e P_2 P_3.
Completion (session-1 Lemma 4, odd L): with M' = M(a)M(c)...M(w), g = gcd(A',C'), N = A'/g, h = C'/g,
    R = N^2 - k h^2 > 0,  s = 2uHzh/(gR) - B'/A' in Z, s >= w,  t = 2Hghs/z in Z,  q = 4kh^2/R in Z,  t < q.
Also records: local survivors (r08-test1 C3 adjacent + vertex tests), R | 4 gcd(k, N^2) (s2 Lemma P1),
0 < R < h^2, R <= RMAX(size window from s >= w).
Usage: py -X utf8 -B odd7.py HMAX [HMIN] [NPROC]
"""
import sys
from math import gcd, isqrt
from multiprocessing import Pool
from sympy import factorint

PAIRS = [(u, f) for u in range(2, 25) for f in range(1, 5)
         if u * f * f < 25 and all(u % (p * p) for p in range(2, 5))]


def Pc(ws):
    # path continuant P(ws): P_{-1}=P_0=1, P_j = d_j P_{j-1} + d_{j-1} P_{j-2}
    pm, p, prev = 1, 1, 1
    for i, d in enumerate(ws):
        if i == 0:
            pm, p = p, d + 1
        else:
            pm, p = p, d * p + prev * pm
        prev = d
    return p


def prod(ws):
    r = 1
    for x in ws:
        r *= x
    return r


def feasible(ws, H, z):
    # R(ws) >= H/z  <=>  P z >= H pi
    return Pc(ws) * z >= H * prod(ws)


def below(ws, H, z):
    return Pc(ws) * z < H * prod(ws)


def divisors_from(F):
    ds = [1]
    for p, e in F.items():
        ds = [d * p ** i for d in ds for i in range(e + 1)]
    return ds


def mat(word):
    A, B, C, D = 1, 0, 0, 1
    for x in word:
        A, B, C, D = A * x + B, A * x, C * x + D, C * x
    return A, B, C, D


def local_ok(I, z):
    n = len(I)
    D = [1] + list(I) + [1]
    for v in range(1, n + 1):
        if z % gcd(D[v], D[v - 1] * D[v + 1]):
            return False
        if (z * Pc(I[:max(v - 2, 0)]) * Pc(I[v + 1:])) % D[v]:
            return False
    return True


def egypt(u, f, H):
    z = H - f
    k = u * H * H
    a = isqrt(k)
    out = []
    c = a + 1
    fz = factorint(z)
    while feasible([c, c + 1, c + 2, c + 3, c + 4], H, z):
        if below([c], H, z):
            d = c + 1
            while feasible([c, d, d + 1, d + 2, d + 3], H, z):
                if below([c, d], H, z):
                    P2 = Pc([c, d])
                    f2 = factorint(P2)
                    e = d + 1
                    while feasible([c, d, e, e + 1, e + 2], H, z):
                        P3 = e * P2 + d * (c + 1)
                        pi3 = c * d * e
                        U = H * pi3 - z * P3
                        if U > 0:
                            K = z * z * e * P2 * P3
                            F = {}
                            for part in (fz, fz, factorint(e), f2, factorint(P3)):
                                for p, m in part.items():
                                    F[p] = F.get(p, 0) + m
                            a2, a3 = z * e * P2, z * P3
                            for X in divisors_from(F):
                                if (X + a2) % U:
                                    continue
                                b = (X + a2) // U
                                if b <= e:
                                    continue
                                Y = K // X
                                if (Y + a3) % U:
                                    continue
                                w = (Y + a3) // U
                                if w <= b:
                                    continue
                                I = (c, d, e, b, w)
                                assert Pc(I) * z == H * prod(I)
                                out.append(I)
                        e += 1
                d += 1
        c += 1
    return out


def complete(u, f, H, I):
    z = H - f
    k = u * H * H
    a = isqrt(k)
    A, B, C, D = mat((a,) + I)
    g = gcd(A, C)
    N, h = A // g, C // g
    R = N * N - k * h * h
    rec = dict(R=R, g=g, N=N, h=h)
    rec['Rpos'] = R > 0
    rec['Rlt'] = 0 < R < h * h
    rec['Rdiv'] = R > 0 and (4 * gcd(k, N * N)) % R == 0
    ok = False
    if R > 0:
        num = 2 * u * H * z * h * A - B * g * R   # s = num / (g R A)
        den = g * R * A
        if num % den == 0:
            s = num // den
            if s >= I[-1] and (2 * H * g * h * s) % z == 0 and (4 * k * h * h) % R == 0:
                t = 2 * H * g * h * s // z
                q = 4 * k * h * h // R
                ok = t < q
    rec['complete'] = ok
    return rec


def task(args):
    u, f, H = args
    k = u * H * H
    a = isqrt(k)
    if H - f <= 0 or a * a == k:
        return (u, f, H, 0, 0, [], [])
    if (2 * a * a) % (k - a * a) == 0:
        return (u, f, H, 0, 0, [], [])
    sols = egypt(u, f, H)
    loc = []
    stats = []
    for I in sols:
        r = complete(u, f, H, I)
        lo = local_ok(I, H - f)
        stats.append((lo, r['Rpos'], r['Rlt'], r['Rdiv'], r['complete']))
        if lo:
            loc.append((H, I, r['R'], r['h']))
    return (u, f, H, len(sols), len(loc), loc, stats)


if __name__ == '__main__':
    hmax = int(sys.argv[1])
    hmin = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    nproc = int(sys.argv[3]) if len(sys.argv) > 3 else 14
    jobs = [(u, f, H) for (u, f) in PAIRS for H in range(max(hmin, f + 1), hmax + 1)]
    jobs.sort(key=lambda x: -x[2])
    tot = {}
    agg = {}
    survivors = []
    with Pool(nproc) as pool:
        for (u, f, H, n, nl, loc, stats) in pool.imap_unordered(task, jobs, chunksize=4):
            t = tot.setdefault((u, f), [0, 0])
            t[0] += n
            t[1] += nl
            for st in stats:
                agg[st] = agg.get(st, 0) + 1
            survivors += [(u, f) + x for x in loc]
    print('pairs', PAIRS)
    print('H range', hmin, hmax)
    for key in sorted(tot):
        print('u,f', key, 'egyptian', tot[key][0], 'local survivors', tot[key][1])
    print('(local_ok, R>0, 0<R<h^2, R|4gcd(k,N^2), complete) -> count')
    for st in sorted(agg):
        print(st, agg[st])
    print('total egyptian', sum(v[0] for v in tot.values()),
          'local', sum(v[1] for v in tot.values()),
          'complete', sum(c for st, c in agg.items() if st[4]))
    survivors.sort()
    for x in survivors[:40]:
        print('surv', x)
