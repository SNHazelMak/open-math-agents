NAME = "c12112201278b29"
PARENT = "c121121373785c3"
IDEA = "Add finite-amplitude random kick tunnelling from the 5 lowest archived minima (amplitudes 0.03-0.15) as a third move type alongside parity-sector and phase-seed starts."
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
    inversion = np.array([5 * (-a % 5) + (-b % 5) for a in range(5) for b in range(5)])
    parity = np.eye(25)[inversion]
    eigenvalues, basis = np.linalg.eigh(parity)
    sectors = [basis[:, eigenvalues < 0], basis[:, eigenvalues > 0]]
    while time.time() - t0 < budget_s:
        r = rng.random()
        if out and r < 0.25:
            # Tunnel away from the current best basin with a finite random kick, then polish.
            base = out[min(int(rng.integers(min(len(out), 5))), len(out) - 1)][1]
            amp = rng.choice([0.03, 0.08, 0.15])
            psi0 = base + amp * (rng.normal(size=25) + 1j * rng.normal(size=25)) / 5
            psi0 /= np.linalg.norm(psi0)
        elif r < 0.6:
            B = sectors[rng.integers(2)]
            k = B.shape[1]

            def sector_obj(z):
                value, grad = value_and_grad(np.r_[B @ z[:k], B @ z[k:]])
                return value, np.r_[B.T @ grad[:25], B.T @ grad[25:]]

            z = minimize(sector_obj, rng.normal(size=2 * k), jac=True,
                         method="L-BFGS-B", options={"maxiter": 500, "gtol": 1e-9}).x
            psi0 = B @ (z[:k] + 1j * z[k:])
            psi0 /= np.linalg.norm(psi0)
            psi0 += 0.004 * (rng.normal(size=25) + 1j * rng.normal(size=25))
        else:
            th0 = rng.uniform(0, 2 * np.pi, 25)
            th = minimize(phase_obj, th0, jac=True, method="L-BFGS-B", options={"maxiter": 2000, "gtol": 1e-10}).x
            psi0 = np.exp(1j * th) / 5
        P, psi = local_min(psi0, gtol=1e-10)
        out.append((P, psi)); n += 1
        if n % 20 == 0:
            log(best=min(o[0] for o in out), restarts=n, n_eval=n)
    out.sort(key=lambda o: o[0])
    return [o[1] for o in out[:200]]
