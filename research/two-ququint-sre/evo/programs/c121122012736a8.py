NAME = "c121122012736a8"
PARENT = "c12112146108166"
IDEA = "Anneal a soft penalty on near-zero nonidentity Weyl intensities before true-purity polishing."
import time
import numpy as np
from scipy.optimize import minimize
from engine.core import OM, SHIFT, SHIFTNEG, char, value_and_grad, local_min, random_state, to_x, to_psi


def shaped_and_grad(x, weight):
    psi = x[:25] + 1j * x[25:]
    n2 = float(np.vdot(psi, psi).real)
    c = char(psi) / n2
    q = np.abs(c) ** 2
    scale = 0.015
    soft = np.exp(-q / scale)
    soft[0, 0] = 0
    F = (np.sum(q ** 2) + weight * soft.sum()) / 25
    slope = (2 * q - weight * soft / scale) / 25
    A = (slope * c.conj()) @ OM
    t1 = (A * psi)[np.arange(25)[:, None], SHIFTNEG].sum(0)
    t2 = (A.conj() * psi[SHIFT]).sum(0)
    grad = 2 * (t1 + t2 - 2 * np.sum(slope * q) * psi) / n2
    return F, to_x(grad)


def tunnel_start(psi, rng):
    psi = psi / np.linalg.norm(psi)
    angle = rng.uniform(0.35, 0.85)
    best = (np.inf, None)
    for _ in range(8):
        tangent = random_state(rng)
        tangent -= np.vdot(psi, tangent) * psi
        tangent /= np.linalg.norm(tangent)
        for sign in (-1, 1):
            x = to_x(np.cos(angle) * psi + sign * np.sin(angle) * tangent)
            value, _ = value_and_grad(x)
            if value < best[0]:
                best = value, x
    return best[1]


def search(rng, budget_s, log):
    t0, out, n = time.monotonic(), [], 0
    archive = {}
    while time.monotonic() - t0 < budget_s:
        if n % 2 and archive:
            seeds = list(archive.values())
            x = tunnel_start(seeds[rng.integers(len(seeds))], rng)
        else:
            x = to_x(random_state(rng))
        if n % 3 != 0:
            for weight in (0.008, 0.002):
                if time.monotonic() - t0 >= budget_s:
                    break
                x = minimize(shaped_and_grad, x, args=(weight,), jac=True, method="L-BFGS-B",
                             options={"maxiter": 180, "gtol": 1e-8}).x
        P, psi = local_min(to_psi(x), gtol=1e-10)
        out.append((P, psi)); n += 1
        archive.setdefault(round(P, 8), psi)
        if n % 10 == 0:
            log(best=min(o[0] for o in out), restarts=n, n_eval=n)
    out.sort(key=lambda o: o[0])
    return [o[1] for o in out[:200]]

