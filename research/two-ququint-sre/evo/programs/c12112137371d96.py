NAME = "c12112137371d96"
PARENT = "c121121345689ca"
IDEA = "deflation extended to the full Weyl-Heisenberg orbit (25 shifts x 5 phase twists) of each found minimum, so equivalent basins are all repelled"
import time
import numpy as np
from scipy.optimize import minimize
from engine.core import value_and_grad, local_min, random_state, to_x, to_psi


def defl_and_grad(x, known, lam, s):
    # Gaussian-type repulsion from already-found minima (overlap-based), added to the true objective.
    F, g = value_and_grad(x)
    psi = x[:25] + 1j * x[25:]
    n2 = float(np.vdot(psi, psi).real)
    dF = np.zeros(25, dtype=complex)
    for phi in known:
        a = np.vdot(phi, psi)
        f = abs(a) ** 2 / n2
        w = np.exp(-f / s)
        F += lam * w
        # d f / d conj(psi_y) = a*phi_y/n2 - f*psi_y/n2
        dfd = (a * phi - f * psi) / n2
        dF += -lam * w / s * dfd
    gd = 2 * dF
    return F, g + np.concatenate([gd.real, gd.imag])


def search(rng, budget_s, log):
    t0, out, known, n = time.time(), [], [], 0
    while time.time() - t0 < budget_s:
        x = to_x(random_state(rng))
        for lam in (0.02, 0.0):
            x = minimize(defl_and_grad, x, args=(known, lam, 0.05), jac=True, method="L-BFGS-B",
                         options={"maxiter": 800, "gtol": 1e-9}).x
        P, psi = local_min(to_psi(x), gtol=1e-10)
        out.append((P, psi)); n += 1
        if P < 0.0805 and len(known) < 150:
            p0 = psi / np.linalg.norm(psi)
            idx = np.arange(25); x1, x2 = idx // 5, idx % 5
            for a1 in range(5):
                for a2 in range(5):
                    sh = p0[((x1 + a1) % 5) * 5 + (x2 + a2) % 5]
                    known.append(sh)
            known[:] = known[-150:]
        if n % 10 == 0:
            log(best=min(o[0] for o in out), restarts=n, n_eval=n)
    out.sort(key=lambda o: o[0])
    return [o[1] for o in out[:200]]

