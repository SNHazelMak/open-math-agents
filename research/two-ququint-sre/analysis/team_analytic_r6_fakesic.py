"""Team analytic r6: check the identity f-hat = unitary FT and  sum_u f^4 = sum_z |c|^4 numerically, then test the
relaxation: does a 'fake SIC' f exist: real f on F_5^4, c = unitary FT of f, c(0)=1, |c(z)|^2 = 1/26 (z != 0),
sum f^4 = sum |c|^4 = 25/13, |f| <= 1, all 3900 Lagrangian-coset sums >= 0 ?   (numerical search over phases)"""
import numpy as np, itertools
from scipy.optimize import minimize
from engine.core import D, OMEGA, random_state
from analysis.team_analytic_r6_invariants import wigner
from analysis.stab_moments import symp, lagrangians, weyl

pts = np.array(list(itertools.product(range(D), repeat=4)))
SY = np.array([[symp(z, w) for w in pts] for z in pts])
F = OMEGA ** SY / 25.0   # unitary symplectic FT

if __name__ == "__main__":
    rng = np.random.default_rng(0)
    psi = random_state(rng)
    f = wigner(psi)
    # compare with c(z) = <psi|W_z|psi>
    cz = np.array([np.vdot(psi, weyl(z) @ psi) for z in pts])
    for sgn in (1, -1):
        for scale in (1, 2, 3, 4):
            c_try = (OMEGA ** ((sgn * scale * SY) % 5) / 25.0) @ f
            if np.allclose(np.abs(c_try), np.abs(cz)):
                print("FT match |c|: sign", sgn, "scale", scale, " exact match:", np.allclose(c_try, cz), np.allclose(c_try, cz.conj()))
    print("sum f^4", (f**4).sum(), " sum |c|^4", (np.abs(cz)**4).sum())
