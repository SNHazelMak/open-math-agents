"""Team analytic r6: numerical check of the exact identities used in round6.md (Lemmas 1-4):
(1) S - 12/13 = sum_{z!=0}(|c|^2-1/26)^2;  (2) each nonzero label lies in l^perp for exactly 31 of the 156 lines;
(4) V_{l0-perp} = sum_{j!=0}(|r^(j)|^2-t)^2 + sum_{wbar!=0}[5(A_0-t)^2 + 10(|A_1|^2+|A_2|^2)]."""
import numpy as np, itertools
from engine.core import char, random_state, OMEGA
from analysis.team_analytic_r6_perpline import MASK
from analysis.stab_moments import symp
t = 1 / 26
rng = np.random.default_rng(5)
psi = random_state(rng); c = char(psi); a2 = np.abs(c) ** 2
S = (a2 ** 2).sum() - 1
print("(1)", S - 12 / 13, (a2.ravel()[1:] - t).__pow__(2).sum())
pts = [p for p in itertools.product(range(5), repeat=4) if any(p)]
lines = {frozenset(tuple((k * np.array(p)) % 5) for k in range(1, 5)) for p in pts}
cnt = {p: 0 for p in pts}
for L in lines:
    z = next(iter(L))
    for w in pts:
        if symp(np.array(z), np.array(w)) == 0: cnt[w] += 1
print("(2) #lines", len(lines), " counts", set(cnt.values()))
A = psi.reshape(5, 5); r = (np.abs(A) ** 2).sum(1); phi = A / np.sqrt(r)[:, None]
V = (MASK * (a2 - t) ** 2).sum()
rh = np.array([(r * OMEGA ** (j * np.arange(5))).sum() for j in range(5)])
tot = ((np.abs(rh[1:]) ** 2 - t) ** 2).sum()
for u2 in range(5):
    for v2 in range(5):
        if u2 == 0 and v2 == 0: continue
        e = np.array([(np.conj(phi[k][(np.arange(5) + u2) % 5]) * OMEGA ** (v2 * np.arange(5)) * phi[k]).sum() for k in range(5)])
        a = r * e
        Am = [(a[(np.arange(5) + m) % 5] * np.conj(a)).sum() for m in range(3)]
        tot += 5 * (Am[0].real - t) ** 2 + 10 * (abs(Am[1]) ** 2 + abs(Am[2]) ** 2)
print("(4)", V, tot)
