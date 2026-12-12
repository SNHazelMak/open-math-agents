NAME = "c12112155499f9d"
PARENT = "c12112140320d76"
IDEA = "Optimize a continuous cubic/quartic finite-field phase ansatz in random linear coordinates before unrestricted purity polishing."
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
    x, y = np.indices((5, 5)).reshape(2, 25)
    while time.time() - t0 < budget_s:
        r = rng.random()
        if r < 0.6:
            if r < 0.3:
                B = sectors[rng.integers(2)]
            elif r < 0.85:
                a, b = x, (y + rng.integers(5) * x) % 5
                if rng.integers(2):
                    a, b = b, a
                powers = [(d - j, j) for d in (3, 4) for j in range(d + 1)]
                A = np.column_stack([((a**i * b**j + 2) % 5 - 2) for i, j in powers])

                def polynomial_obj(coeff):
                    value, grad = phase_obj(A @ coeff)
                    return value, A.T @ grad

                coeff = 2 * np.pi * rng.integers(5, size=A.shape[1]) / 5
                coeff += rng.normal(scale=0.15, size=coeff.shape)
                fit = minimize(polynomial_obj, coeff, jac=True, method="L-BFGS-B",
                               options={"maxiter": 120, "gtol": 1e-8})
                psi0 = np.exp(1j * (A @ fit.x)) / 5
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
        if n % 20 == 0:
            log(best=min(o[0] for o in out), restarts=n, n_eval=n)
    out.sort(key=lambda o: o[0])
    return [o[1] for o in out[:200]]


