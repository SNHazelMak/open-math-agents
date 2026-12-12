"""Team analytic r6: local SIC-feasibility tests. For a subset Z of nonzero labels define
V_Z(psi) = sum_{z in Z} (|c(z)|^2 - 1/26)^2.  Since sum_{z!=0}(|c|^2-1/26)^2 = S - 12/13 exactly, and
the subgroup l^perp\\0 (l an isotropic line) covers each nonzero label 31 times over the 156 lines,
S - 12/13 >= (156/31) min_psi V_{l^perp\\0}(psi).  Is that min > 0?  (floating-point exploration)"""
import numpy as np
from scipy.optimize import minimize
from engine.core import char, OM, SHIFT, SHIFTNEG, N, _R, random_state, to_x, to_psi
from analysis.team_analytic_r6_perpline import MASK

def vg(x, mask=MASK, t=1/26):
    psi = x[:N] + 1j * x[N:]
    n2 = float(np.vdot(psi, psi).real)
    c = char(psi) / n2; a2 = np.abs(c) ** 2
    F = float((mask * (a2 - t) ** 2).sum())
    # dF/dconj(psi): c depends on psi/|psi|; use chain rule via unnormalized char C = n2 * c
    Dm = mask * 2 * (a2 - t) * np.conj(c)       # dF/dc-ish weights
    A = Dm @ OM
    t1 = (A * psi[None, :])[_R, SHIFTNEG].sum(0)
    t2 = (np.conj(A) * psi[SHIFT]).sum(0)
    d = (t1 + t2) / n2
    # derivative of 1/n2 normalization: a2 = |C|^2/n2^2
    d = d - 2 * float((mask * 2 * (a2 - t) * a2).sum()) * psi / n2
    g = 2 * d
    return F, np.concatenate([g.real, g.imag])

if __name__ == "__main__":
    rng = np.random.default_rng(1); x = to_x(random_state(rng)) * 1.3; f0, g0 = vg(x)
    e = np.zeros(50); e[7] = 1e-6; print("grad check", (vg(x + e)[0] - vg(x - e)[0]) / 2e-6, g0[7])
    vals = []
    for k in range(100):
        r = minimize(vg, to_x(random_state(rng)), jac=True, method="L-BFGS-B", options={"maxiter": 5000, "gtol": 1e-14, "ftol": 1e-18})
        vals.append(r.fun)
    vals = np.sort(vals); print("smallest V_{l-perp} over 100 starts:", vals[:8])
