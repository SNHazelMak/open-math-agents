"""Search condition-(i) words and test lambda integrality and lambda<=q."""
from fractions import Fraction as F
import itertools

def search(q, L):
    D = q * (q + 4)
    hits = []
    def rec(prefix, lo):
        if len(prefix) == L:
            u, v = F(q, 2), F(1, 2)
            states = [(u, v)]
            for b in reversed(prefix):
                nrm = u * u - v * v * D
                iu, iv = u / nrm, -v / nrm
                u, v = b * (1 + iu), b * iv
                states.append((u, v))
            # condition (i) at x1: N(2x1+1)=1, x1 is the last state (after all backward steps)
            x, y = u, v
            if (2 * x + 1) ** 2 - 4 * y * y * D == 1:
                states.reverse()
                lams = [s[0] / s[1] for s in states]
                hits.append((prefix, lams))
            return
        for b in range(lo, q):
            rec(prefix + [b], b)
    rec([], 1)
    return hits

nonint = []
over = []
total = 0
for L in (2, 3, 4):
    qmax = {2: 30, 3: 24, 4: 16}[L]
    for q in range(2, qmax):
        hits = search(q, L)
        for digs, lams in hits:
            total += 1
            if any(lam.denominator != 1 for lam in lams):
                nonint.append((q, digs, [str(x) for x in lams]))
            if any(lam > q for lam in lams):
                over.append((q, digs, [str(x) for x in lams]))
            if any(lam < 0 for lam in lams):
                over.append(("neg", q, digs, [str(x) for x in lams]))
print("total (i) hits", total)
print("nonintegral lambda", len(nonint))
print("examples", nonint[:8])
print("lambda>q or neg", len(over))
print("over ex", over[:8])
