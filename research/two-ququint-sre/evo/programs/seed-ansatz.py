NAME = "s_ansatz"
PARENT = None
IDEA = "flat-amplitude phase states psi(x)=exp(i theta_x)/5: optimise the 25 phases from random/quadratic-form starts, then release amplitudes and polish"
import time
import numpy as np
from scipy.optimize import minimize
from engine.core import value_and_grad, local_min, to_x


def phase_obj(th):
    psi = np.exp(1j * th) / 5
    F, g = value_and_grad(to_x(psi))
    gc = g[:25] + 1j * g[25:]
    # d/dth of psi = i psi; dF/dth = Re(conj(gc) * i psi)
    return F, np.real(np.conj(gc) * 1j * psi)


def search(rng, budget_s, log):
    t0, out, n = time.time(), [], 0
    xs = np.array([(a, b) for a in range(5) for b in range(5)])
    while time.time() - t0 < budget_s:
        if rng.random() < 0.5:
            Q = rng.integers(0, 5, size=(2, 2)); l = rng.integers(0, 5, size=2)
            th0 = 2 * np.pi / 5 * (np.einsum("xi,ij,xj->x", xs, Q, xs) + xs @ l) + 0.3 * rng.normal(size=25)
        else:
            th0 = rng.uniform(0, 2 * np.pi, 25)
        th = minimize(phase_obj, th0, jac=True, method="L-BFGS-B", options={"maxiter": 2000, "gtol": 1e-10}).x
        P, psi = local_min(np.exp(1j * th) / 5, gtol=1e-10)
        out.append((P, psi)); n += 1
        if n % 20 == 0:
            log(best=min(o[0] for o in out), restarts=n, n_eval=n)
    out.sort(key=lambda o: o[0])
    return [o[1] for o in out[:200]]
