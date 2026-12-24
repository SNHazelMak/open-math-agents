"""Verifier side-check: are all 57 moments real without the real averaging,
i.e. is every histogram's inverse in its orbit under left/right multiplication
alone (order-36 group)?  Also re-check the weight distribution formula."""
import itertools
from math import comb
S3 = list(itertools.permutations(range(3)))
idx = {p: i for i, p in enumerate(S3)}
comp = lambda p, q: tuple(p[q[i]] for i in range(3))
def inv(p):
    r = [0] * 3
    for i, x in enumerate(p): r[x] = i
    return tuple(r)
maps = [[idx[comp(comp(a, g), b)] for g in S3] for a in S3 for b in S3]
assert len({tuple(m) for m in maps}) == 36
invm = [idx[inv(g)] for g in S3]
def act(m, h):
    o = [0] * 6
    for i, c in enumerate(h): o[m[i]] += c
    return tuple(o)
hists = [h for h in itertools.product(range(9), repeat=6) if sum(h) == 8]
seen, orbits = set(), []
for h in hists:
    if h in seen: continue
    orb = {act(m, h) for m in maps}
    seen |= orb; orbits.append(orb)
bad = [min(o) for o in orbits if act(invm, next(iter(o))) not in o]
print("orbits under order-36 group:", len(orbits), " orbits not closed under inversion:", len(bad))
w = [comb(8, k) * sum((-1) ** (k - j) * comb(k, j) * 4 ** max(0, 2 * j - 8) for j in range(k + 1)) for k in range(9)]
print("weight distribution:", w, "sum", sum(w), "= 4^8:", sum(w) == 4 ** 8)

ev = [idx[p] for p in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]]
od = [i for i in range(6) if i not in ev]
for h in bad:
    E = sorted(h[i] for i in ev); O = sorted(h[i] for i in od)
    print("  non-self-inverse 36-orbit rep", h, "even counts", E, "odd counts", O,
          "deletable (z+w>=4):", E[-1] + O[-1] >= 4)
assert all(sorted(h[i] for i in ev)[-1] + sorted(h[i] for i in od)[-1] >= 4 for h in bad)
print("All non-self-inverse orbits are deletable, hence have fixed real values;"
      " the 3 free orbits are self-inverse, so their moments are real.")
