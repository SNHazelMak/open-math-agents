NAME = "c12112151086e21"
PARENT = "seed-multistart"
IDEA = "second-order check: finite-difference Hessian at each polished point; if negative curvature, step along the most negative eigenvector (both signs) and re-polish on the true objective"
import time
import numpy as np
from engine.core import local_min, random_state, value_and_grad, to_x, to_psi


def _hess_min_eig(x, deadline, h=1e-5):
    n = x.size
    H = np.empty((n, n))
    for i in range(n):
        if time.time() > deadline:
            raise TimeoutError
        e = np.zeros(n); e[i] = h
        H[:, i] = (value_and_grad(x + e)[1] - value_and_grad(x - e)[1]) / (2 * h)
    H = 0.5 * (H + H.T)
    w, V = np.linalg.eigh(H)
    return w, V


def _escape(P, psi, rng, t0, budget_s):
    x = to_x(psi)
    try:
        w, V = _hess_min_eig(x, t0 + 0.8 * budget_s)
    except Exception:
        return []
    res = []
    # the zero-mode of norm/phase gauge is ignored by taking the most negative eigen-directions
    for k in np.argsort(w)[:3]:
        if w[k] > -1e-8 or time.time() - t0 > budget_s:
            continue
        for s in (+1.0, -1.0):
            x0 = x + s * 0.05 * V[:, k] / np.sqrt(abs(w[k]) + 1e-12) ** 0.5
            if time.time() - t0 > 0.9 * budget_s:
                return res
            P2, psi2 = local_min(to_psi(x0), gtol=1e-10, maxiter=3000)
            res.append((P2, psi2))
    return res


def search(rng, budget_s, log):
    t0, out, n = time.time(), [], 0
    while time.time() - t0 < budget_s:
        P, psi = local_min(random_state(rng), gtol=1e-10, maxiter=3000)
        out.append((P, psi)); n += 1
        if n % 5 == 0 and time.time() - t0 < 0.6 * budget_s:
            out.extend(_escape(P, psi, rng, t0, budget_s))
        if n % 20 == 0:
            log(best=min(o[0] for o in out), restarts=n, n_eval=n)
    out.sort(key=lambda o: o[0])
    log(best=out[0][0], restarts=n, n_eval=n)
    return [o[1] for o in out[:200]]
