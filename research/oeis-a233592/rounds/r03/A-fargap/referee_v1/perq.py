"""Per-q exact backward DFS (referee check of C1-C4 instance by instance).

For a fixed q, works exactly in Q(S), S = sqrt(q(q+4)).  Uses only the true C1
constraints with B = q/L - 2 (no polynomial enclosures):
 interior (node index i >= 4):  B/(B+1) < Z_i - M < M/B,  root also M <= q-1
 endpoint (node i = 3, depth >= 2): B/(2B+1) < Z_3 - M < M/(2B), then
   Z_2 = M/(Z_3-M) must have an odd integer in (Z_2, Z_2 + 1/(B+1)).
Reports interior nodes reaching `depth` and endpoint survivors.
"""
from fractions import Fraction as F
from math import isqrt, floor
import random
import sys


class QS:
    def __init__(self, q):
        self.D = q * (q + 4)

    def sign(self, x, y):
        if x >= 0 and y >= 0:
            return 0 if (x == 0 and y == 0) else 1
        if x <= 0 and y <= 0:
            return -1
        d = x * x - y * y * self.D
        return (1 if x > 0 else -1) * (1 if d > 0 else -1)

    def floor(self, x, y):
        # approximate then correct exactly
        P = 10 ** 30
        approx = x + y * F(isqrt(self.D * P * P), P)
        f = floor(approx)
        while self.sign(x - f, y) < 0:
            f -= 1
        while self.sign(x - f - 1, y) >= 0:
            f += 1
        return f

    def div(self, a, b, u, v):
        n = u * u - v * v * self.D
        return ((a * u - b * v * self.D) / n, (b * u - a * v) / n)


def run_q(q, L, depth):
    K = QS(q)
    B = F(q) / L - 2
    alpha = (F(q, 2), F(1, 2))
    surv, ends = [], []

    def lt(z1, z2):  # z1 < z2
        return K.sign(z2[0] - z1[0], z2[1] - z1[1]) > 0

    def opts(Z, f, root):
        x, y = Z
        lo = K.floor(x * f * B / (f * B + 1), y * f * B / (f * B + 1))
        hi = K.floor(x - B / (f * B + 1), y)
        res = []
        for M in range(max(lo, 1), hi + 1):
            if root and M > q - 1:
                continue
            g = (x - M, y)
            if lt((B / (f * B + 1), F(0)), g) and lt(g, (F(M) / (f * B), F(0))):
                res.append(M)
        return res

    def visit(Z, path):
        if len(path) == depth:
            surv.append(path)
            return
        for M in opts(Z, 1, not path):
            g = (Z[0] - M, Z[1])
            visit(K.div(F(M), F(0), g[0], g[1]), path + (M,))
        if len(path) >= 2:
            for M in opts(Z, 2, False):
                g = (Z[0] - M, Z[1])
                Z2 = K.div(F(M), F(0), g[0], g[1])
                fl = K.floor(*Z2)
                for o in (fl + 1, fl + 2):
                    if o % 2 == 1 and lt((o - Z2[0], -Z2[1]), (1 / (B + 1), F(0))):
                        ends.append(path + (M, 'end', o))

    visit(alpha, ())
    return surv, ends


if __name__ == '__main__':
    L = F(sys.argv[1]); depth = int(sys.argv[2]); par = int(sys.argv[3])
    lo, hi = int(sys.argv[4]), int(sys.argv[5]); nrand = int(sys.argv[6])
    qs = [q for q in range(lo, hi) if q % 2 == par]
    rng = random.Random(12345)
    qs += [rng.randrange(10 ** 4, 10 ** 13) * 2 + par for _ in range(nrand)]
    S, E = {}, {}
    for q in qs:
        s, e = run_q(q, L, depth)
        if s:
            S[q] = s
        if e:
            E[q] = e
    print('L', L, 'depth', depth, 'parity', par, 'q tested', len(qs))
    print('q with interior survivors:', len(S), 'q with endpoints:', len(E))
    if len(sys.argv) > 7:
        mods = [tuple(map(int, t.split(':'))) for t in sys.argv[7].split(',')]
        bad = [q for q in S if not any(q % n == s for s, n in mods)]
        print('survivor q outside claimed classes:', bad[:20], len(bad))
    print('sample survivors:', list(S.items())[:3])
    print('sample endpoints:', list(E.items())[:3])
