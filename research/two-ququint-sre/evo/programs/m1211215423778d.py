NAME = "c12112134568ad0"
PARENT = "seed-ansatz"
IDEA = "tunnel out of polished minima with random tangent-space kicks before true-objective polishing"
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
        # Tunnelling kicks deliberately leave the current basin, while preserving
        # normalization, and let the full objective choose a genuinely new basin.
        if time.time() - t0 < budget_s:
            for scale in (0.08, 0.2):
                kick = rng.normal(size=25) + 1j * rng.normal(size=25)
                kick -= np.vdot(psi, kick).real * psi
                q = psi + scale * kick / max(np.linalg.norm(kick), 1e-12)
                Pk, psik = local_min(q / np.linalg.norm(q), gtol=1e-10)
                out.append((Pk, psik)); n += 1
        if n % 20 == 0:
            log(best=min(o[0] for o in out), restarts=n, n_eval=n)
    out.sort(key=lambda o: o[0])
    return [o[1] for o in out[:200]]
