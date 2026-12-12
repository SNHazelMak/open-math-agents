NAME = "c121121510825e0"
PARENT = "c12112140320d76"
IDEA = "After polishing, estimate random Hessian curvatures and kick along negative-curvature directions to escape 49/625 saddles."
import time
import numpy as np
from scipy.optimize import minimize
from engine.core import value_and_grad, local_min, to_x


def saddle_kick(psi, rng):
    """Use cheap finite-difference Hessian probes to leave a stationary saddle."""
    x = to_x(psi)
    _, g0 = value_and_grad(x)
    best = None
    eps = 2e-3
    for _ in range(5):
        d = rng.normal(size=50)
        d -= d.dot(x) * x / max(x.dot(x), 1e-30)
        d /= max(np.linalg.norm(d), 1e-30)
        _, gp = value_and_grad(x + eps * d)
        _, gm = value_and_grad(x - eps * d)
        curv = d.dot((gp - gm) / (2 * eps))
        if best is None or curv < best[0]:
            best = (curv, d)
    if best[0] < -1e-5:
        y = x + min(0.12, 0.035 * np.sqrt(abs(best[0]) / 1e-5)) * best[1]
        q = y[:25] + 1j * y[25:]
        return q / np.linalg.norm(q)
    return psi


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
        if r < 0.6:
            if r < 0.3:
                B = sectors[rng.integers(2)]
            else:
                a, b = [(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)][rng.integers(6)]
                T = np.eye(25)[[5 * ((x // 5 + a) % 5) + (x % 5 + b) % 5 for x in range(25)]]
                w, V = np.linalg.eig(T)
                j = rng.integers(5)
                M = V[:, np.abs(w - np.exp(2j * np.pi * j / 5)) < 1e-6]
                B = np.linalg.qr(M)[0]
            k = B.shape[1]

            def sector_obj(z):
                p = B @ (z[:k] + 1j * z[k:])
                value, grad = value_and_grad(np.r_[p.real, p.imag])
                gz = B.conj().T @ (grad[:25] + 1j * grad[25:])
                return value, np.r_[gz.real, gz.imag]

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
        if rng.random() < 0.35:
            kicked = saddle_kick(psi, rng)
            P2, psi2 = local_min(kicked, gtol=1e-10)
            out.append((P2, psi2))
        if n % 20 == 0:
            log(best=min(o[0] for o in out), restarts=n, n_eval=n)
    out.sort(key=lambda o: o[0])
    return [o[1] for o in out[:200]]


