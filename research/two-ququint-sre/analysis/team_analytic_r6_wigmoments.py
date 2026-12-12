"""Team analytic r6: Wigner-function moments f(u) = <psi|A_u|psi> (sum f = sum f^2 = 25, sum f^4 = 25 P).
Tests whether a Hankel (moment) argument via the third moment sum f^3, or a mana/Holder argument, could beat 1/13."""
import numpy as np
from engine.core import purity, random_state, alltop_f25, local_min
from analysis.team_analytic_r6_invariants import wigner
rng = np.random.default_rng(3)
for k in range(12):
    psi = random_state(rng) if k < 6 else local_min(random_state(rng))[1]
    if k == 11: psi = alltop_f25()
    f = wigner(psi)
    print("P", round(purity(psi), 6), "sum f^4/25", round((f ** 4).sum() / 25, 6), "f3", round((f ** 3).sum(), 4),
          "sum|f|", round(np.abs(f).sum(), 3), "Holder bound 25^3/(sum|f|)^2/25 =", round(25 ** 3 / np.abs(f).sum() ** 2 / 25, 4))
