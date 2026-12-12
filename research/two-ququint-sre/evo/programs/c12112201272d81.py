NAME = "c12112201272d81"
PARENT = "c12112146108166"
IDEA = "Homotopy seeds interpolating Alltop Clifford/Weyl orbit states with product MUB fiducials, polishing path samples on the true purity."
import time
import numpy as np
from scipy.optimize import minimize
from engine.core import value_and_grad, local_min, random_state, to_x, to_psi, alltop_f25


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


def product_mub(rng):
    a, b = rng.integers(5, size=2), rng.integers(5, size=2)
    x = np.arange(5)
    q1 = np.exp(2j * np.pi * (a[0] * x * x + a[1] * x) / 5) / np.sqrt(5)
    q2 = np.exp(2j * np.pi * (b[0] * x * x + b[1] * x) / 5) / np.sqrt(5)
    return np.outer(q1, q2).ravel()


def homotopy_seed(rng):
    base = alltop_f25()
    # Weyl-like orbit representatives avoid repeatedly tracing one identical path.
    arr = base.reshape(5, 5)
    sx, sy = rng.integers(5, size=2)
    orbit = np.roll(np.roll(arr, sx, axis=0), sy, axis=1).ravel()
    target = product_mub(rng)
    alpha = float(rng.choice(np.linspace(0.06, 0.94, 12)))
    return (np.cos(np.pi * alpha / 2) * orbit +
            np.sin(np.pi * alpha / 2) * target) / np.linalg.norm(
                np.cos(np.pi * alpha / 2) * orbit + np.sin(np.pi * alpha / 2) * target)


def search(rng, budget_s, log):
    t0, out, known, n = time.time(), [], [], 0
    archive = {}
    while time.time() - t0 < budget_s:
        if n % 3 == 0:
            x = to_x(homotopy_seed(rng))
        elif n % 2 and archive:
            seeds = list(archive.values())
            x = tunnel_start(seeds[rng.integers(len(seeds))], rng)
        else:
            x = to_x(random_state(rng))
        for lam in (0.02, 0.0):
            x = minimize(defl_and_grad, x, args=(known, lam, 0.05), jac=True, method="L-BFGS-B",
                         options={"maxiter": 800, "gtol": 1e-9}).x
        P, psi = local_min(to_psi(x), gtol=1e-10)
        out.append((P, psi)); n += 1
        archive.setdefault(round(P, 8), psi)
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

