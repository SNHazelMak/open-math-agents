NAME = "c12112143246759"
PARENT = "c121121345689ca"
IDEA = "alternate Haar starts with noisy random cubic/quadratic phase-polynomial states on F_5^2 (support-structured ansatz); then deflation: after each minimum, add exp(-|<phi_k|psi>|^2/n2 / s) repulsion from found minima (tempered), so starts escape the 49/625 basins"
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
        if n % 2:
            a = rng.integers(0, 5, size=(6,)); X1, X2 = np.divmod(np.arange(25), 5)
            ph = (a[0]*X1**3 + a[1]*X1**2*X2 + a[2]*X1*X2**2 + a[3]*X2**3 + a[4]*X1*X2 + a[5]*X1**2) % 5
            p = np.exp(2j*np.pi*ph/5) + 0.3*random_state(rng) * 5
            x = to_x(p/np.linalg.norm(p))
        else:
            x = to_x(random_state(rng))
        for lam in (0.02, 0.0):
            x = minimize(defl_and_grad, x, args=(known, lam, 0.05), jac=True, method="L-BFGS-B",
                         options={"maxiter": 800, "gtol": 1e-9}).x
        P, psi = local_min(to_psi(x), gtol=1e-10)
        out.append((P, psi)); n += 1
        if P < 0.0805 and len(known) < 12:
            known.append(psi / np.linalg.norm(psi))
        if n % 10 == 0:
            log(best=min(o[0] for o in out), restarts=n, n_eval=n)
    out.sort(key=lambda o: o[0])
    return [o[1] for o in out[:200]]

