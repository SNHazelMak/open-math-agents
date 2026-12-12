NAME = "c1211214032da26"
PARENT = "c12112137378609"
IDEA = "basin hopping where odd kicks multiply the minimum by a random F_5^2 quadratic phase omega^(a x1^2+b x1 x2+c x2^2+...) (Clifford-diagonal move) then re-polish on true P, replacing the 2-dim subspace kick"
import time
import numpy as np
from engine.core import local_min, random_state, normalize


def search(rng, budget_s, log):
    t0, out, n = time.time(), [], 0
    P, psi = local_min(random_state(rng))
    cur = (P, psi); out.append(cur)
    sigma = 0.3
    while time.time() - t0 < budget_s:
        kick = rng.normal(size=25) + 1j * rng.normal(size=25)
        if n % 2 == 1:
            # Clifford-diagonal move: multiply by a random quadratic phase over F_5^2
            x1, x2 = np.divmod(np.arange(25), 5)
            a, b, c = rng.integers(0, 5, size=3)
            l1, l2 = rng.integers(0, 5, size=2)
            q = (a * x1 * x1 + b * x1 * x2 + c * x2 * x2 + l1 * x1 + l2 * x2) % 5
            start = normalize(cur[1] * np.exp(2j * np.pi * q / 5) + 0.1 * sigma * kick / np.linalg.norm(kick))
        else:
            start = normalize(cur[1] + sigma * kick / np.linalg.norm(kick))
        P2, psi2 = local_min(start, gtol=1e-10, maxiter=3000)
        out.append((P2, psi2)); n += 1
        if P2 < cur[0] - 1e-12:
            cur = (P2, psi2)
        elif rng.random() < 0.05:
            cur = local_min(random_state(rng))
        sigma = float(np.clip(sigma * (1.1 if P2 >= cur[0] - 1e-12 else 0.9), 0.05, 1.5))
        if n % 20 == 0:
            log(best=min(o[0] for o in out), restarts=n, sigma=sigma, n_eval=n)
    out.sort(key=lambda o: o[0])
    return [o[1] for o in out[:200]]
