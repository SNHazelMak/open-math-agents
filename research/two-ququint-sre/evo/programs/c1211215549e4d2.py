NAME = "c1211215549e4d2"
PARENT = "c1211215108fbbd"
IDEA = "Seed from random states projected onto an eigenspace of a random Weyl/parity/Fourier-type Clifford symmetry (symmetric subspace), then release and polish on true P."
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


def de_start(rng, gens=25, pop=30):
    from engine.core import purity
    f = lambda ph: purity(np.exp(1j * ph) / 5.0)
    P = rng.uniform(0, 2 * np.pi, (pop, 25)); v = np.array([f(p) for p in P])
    for _ in range(gens):
        for i in range(pop):
            a, b, c = P[rng.choice(pop, 3, replace=False)]
            m = rng.random(25) < 0.6
            t = np.where(m, a + 0.7 * (b - c), P[i]); ft = f(t)
            if ft < v[i]:
                P[i], v[i] = t, ft
    return to_x(np.exp(1j * P[np.argmin(v)]) / 5.0)


def sym_start(rng):
    from engine.core import SHIFT, OM
    idx = np.arange(25)
    x1, x2 = idx // 5, idx % 5
    kind = rng.integers(3)
    if kind == 0:
        u = rng.integers(0, 5, 2)
        if not u.any():
            u[0] = 1
        U = np.zeros((25, 25), complex)
        U[idx, SHIFT[(u[0] * 5 + u[1]), idx]] = 1
        U = U @ np.diag(OM[rng.integers(1, 25)])
    elif kind == 1:
        U = np.zeros((25, 25), complex)
        U[idx, ((-x1) % 5) * 5 + (-x2) % 5] = 1
    else:
        A = rng.integers(1, 5)
        U = np.zeros((25, 25), complex)
        U[idx, ((A * x1) % 5) * 5 + (A * x2) % 5] = 1
        U = U @ np.diag(OM[rng.integers(0, 25)])
    w, V = np.linalg.eig(U)
    ph = np.angle(w)
    k = rng.integers(len(w))
    B = V[:, np.abs(ph - ph[k]) < 1e-6]
    Q, _ = np.linalg.qr(B)
    c = rng.normal(size=Q.shape[1]) + 1j * rng.normal(size=Q.shape[1])
    psi = Q @ c
    return to_x(psi / np.linalg.norm(psi))


def search(rng, budget_s, log):
    t0, out, known, n = time.time(), [], [], 0
    archive = {}
    while time.time() - t0 < budget_s:
        if n % 4 == 3:
            x = sym_start(rng)
        elif n % 3 == 2:
            x = de_start(rng)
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




