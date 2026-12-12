NAME = "s_balanced"
PARENT = None
IDEA = "push towards SIC-like balanced q: minimise P + lam * sum_{z!=0} (|c(z)|^2 - 1/26)^2 style flatness penalty, then anneal lam -> 0 and polish"
import time
import numpy as np
from scipy.optimize import minimize
from engine.core import value_and_grad, char, OM, SHIFT, SHIFTNEG, _R, local_min, random_state, to_x, to_psi, purity


def pen_and_grad(x, lam):
    # P itself already equals sum |c|^4 / 25; a flatness penalty on |c|^2 would be another quartic -> use P with
    # an extra weight on the u=0 row (Z-type correlations), which SIC-like states keep at 1/26.
    F, g = value_and_grad(x)
    psi = x[:25] + 1j * x[25:]
    n2 = float(np.vdot(psi, psi).real)
    p = np.abs(psi) ** 2 / n2
    # amplitude flatness: sum (p - 1/25)^2
    pen = float(((p - 1 / 25) ** 2).sum())
    dp = 2 * (p - 1 / 25)
    # d p_x / d conj(psi_y) = psi_y delta / n2 - p_x psi_y / n2
    dconj = (dp * psi - (dp * p).sum() * psi) / n2
    gp = 2 * dconj
    return F + lam * pen, g + lam * np.concatenate([gp.real, gp.imag])


def search(rng, budget_s, log):
    t0, out, n = time.time(), [], 0
    while time.time() - t0 < budget_s:
        x = to_x(random_state(rng))
        for lam in (1.0, 0.1, 0.01):
            x = minimize(pen_and_grad, x, args=(lam,), jac=True, method="L-BFGS-B",
                         options={"maxiter": 1000, "gtol": 1e-9}).x
        P, psi = local_min(to_psi(x), gtol=1e-10)
        out.append((P, psi)); n += 1
        if n % 10 == 0:
            log(best=min(o[0] for o in out), restarts=n, n_eval=n)
    out.sort(key=lambda o: o[0])
    return [o[1] for o in out[:200]]
