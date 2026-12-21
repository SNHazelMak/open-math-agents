"""Literal conjugation and bilinear character tests, in cycle order A then B."""
from collections import Counter
from functools import cache
from itertools import product


Q = 4**8
G = 4  # local high Z; nibble (xhi,xlo,zhi,zlo) in increasing bit order


def par(i):
    return i.bit_count() & 1


def form(a, b):
    return par(((a >> 2) & b) ^ (a & (b >> 2)))


def trans(a):
    return par((a >> 2) & a)


def typ(a):
    return (0 if a == 0 else 1 if a == G else 2 if not form(a, G) else 3)


def histogram(seq, k):
    c = Counter(seq)
    return tuple(c[t] for t in range(k))


def histograms(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for h in histograms(n-i, k-1):
                yield (i,)+h


def kernels():
    f = [tuple(sum((-1)**form(a,b) for b in range(16) if typ(b)==t)
               for t in range(4)) for a in range(16)]
    s = [tuple(sum((-1)**(form(a,b)^trans(b)) for b in range(16) if typ(b)==t)
               for t in range(4)) for a in range(16)]
    F = tuple(f[next(a for a in range(16) if typ(a)==t)] for t in range(4))
    S = tuple(sorted(set(s)))
    assert all(f[a] == F[typ(a)] for a in range(16))
    assert len(S) == 4
    return F, S, tuple(S.index(row) for row in s)


def turn(w):
    return (w[3], *w[:3], w[7], *w[4:7]), (w[3]^w[7]) & 1


def gflip(w):
    m = sum(a&1 for a in w)
    assert m%2 == 0
    sign = (sum((a&1)*((a>>2)&1) for a in w)-m//2)%2
    return tuple(a^G for a in w), sign


def bad_labels():
    # Period-1 or -2 closure modulo g implies period 2 modulo g.
    for a,b,c,d in product(range(16), repeat=4):
        for h in (0,G):
            w = (a,b,a^h,b^h,c,d,c^h,d^h)
            gw, sg = gflip(w)
            v, s = w, 0
            ba = bs = False
            for k in (1,2):
                v, e = turn(v)
                s ^= e
                if v == w or v == gw:
                    u = s ^ (sg if v == gw else 0)
                    ba |= bool(u)
                    bs |= bool(u ^ (k%2))
            if ba or bs:
                yield w, ba, bs


@cache
def poly(rows, h):
    if not any(h):
        return {(0,)*len(rows[0]): 1}
    i = next(i for i,v in enumerate(h) if v)
    k = list(h)
    k[i] -= 1
    out = Counter()
    for m, v in poly(rows, tuple(k)).items():
        for j, a in enumerate(rows[i]):
            if a:
                n = list(m)
                n[j] += 1
                out[tuple(n)] += a*v
    return out
