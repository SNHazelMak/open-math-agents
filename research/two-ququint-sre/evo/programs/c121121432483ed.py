NAME = "c121121432483ed"
PARENT = "c1211214032e212"
IDEA = "Schmidt-structured product-state mixtures as a new basin-seeding family"
import time
import numpy as np
from engine.core import local_min, random_state, normalize


def _structured(rng):
    """Random low-degree F5 phase functions and mixtures of their flat states."""
    pts = np.arange(25).reshape(5, 5)
    states = []
    for _ in range(5):
        a = rng.integers(5, size=10)
        x, y = pts, pts.T
        phase = (a[0] + a[1]*x + a[2]*y + a[3]*x*x + a[4]*x*y +
                 a[5]*y*y + a[6]*x*x*y + a[7]*x*y*y +
                 a[8]*x*x*x + a[9]*y*y*y) % 5
        states.append(np.exp(2j*np.pi*phase/5).ravel() / 5)
    k = int(rng.integers(1, 4))
    w = rng.normal(size=k) + 1j*rng.normal(size=k)
    return normalize(sum(w[j] * states[j] for j in range(k)))


def _product_mix(rng):
    """Superpose a few random separable 5x5 states to probe low-Schmidt-rank basins."""
    k = int(rng.integers(2, 6))
    states = []
    for _ in range(k):
        a = normalize(rng.normal(size=5) + 1j * rng.normal(size=5))
        b = normalize(rng.normal(size=5) + 1j * rng.normal(size=5))
        states.append(np.outer(a, b).ravel())
    w = rng.normal(size=k) + 1j * rng.normal(size=k)
    return normalize(sum(w[j] * states[j] for j in range(k)))


def search(rng, budget_s, log):
    t0, out, n = time.time(), [], 0
    while time.time() - t0 < budget_s:
        r = rng.random()
        seed = _product_mix(rng) if r < 0.45 else (_structured(rng) if r < 0.75 else random_state(rng))
        P, psi = local_min(seed, gtol=1e-10, maxiter=3000)
        out.append((P, psi)); n += 1
        # Cross the basin boundary by homotopy-like blends, then polish on P itself.
        for alpha in (0.18, 0.38, 0.62):
            if time.time() - t0 >= budget_s:
                break
            trial = (1.0 - alpha) * psi + alpha * random_state(rng)
            q, state = local_min(trial, gtol=1e-10, maxiter=1800)
            out.append((q, state)); n += 1
        if n % 20 == 0:
            log(best=min(o[0] for o in out), restarts=n, n_eval=n)
    out.sort(key=lambda o: o[0])
    log(best=out[0][0], restarts=n, n_eval=n)
    return [o[1] for o in out[:200]]
