NAME = "c12112155495032"
PARENT = "c121121373785c3"
IDEA = "Homotopy: linearly interpolate between found minima (random Weyl shift/phase-aligned) and polish the lowest-P path point."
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
        if rng.random() < 0.5:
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
        if len(out) >= 4 and rng.random() < 0.4:
            # homotopy path between two found minima, with random Weyl shift on one endpoint
            a = out[rng.integers(len(out))][1]
            b = out[rng.integers(len(out))][1].reshape(5, 5)
            b = np.roll(b, (rng.integers(5), rng.integers(5)), (0, 1))
            b = (b * np.exp(2j * np.pi * (rng.integers(5) * np.arange(5)[:, None]
                 + rng.integers(5) * np.arange(5)[None, :]) / 5)).ravel()
            b = b * np.exp(-1j * np.angle(np.vdot(b, a)))
            best = None
            for t in np.linspace(0.1, 0.9, 9):
                s = (1 - t) * a + t * b
                s /= np.linalg.norm(s)
                v = value_and_grad(to_x(s))[0]
                if best is None or v < best[0]:
                    best = (v, s)
            P, psi = local_min(best[1], gtol=1e-10)
            out.append((P, psi)); n += 1
        if n % 20 == 0:
            log(best=min(o[0] for o in out), restarts=n, n_eval=n)
    out.sort(key=lambda o: o[0])
    return [o[1] for o in out[:200]]
