NAME = "c12112143244c4b"
PARENT = "seed-basin"
IDEA = "Alternate isotropic kicks with coherent phase defects supported on random affine lines, then polish on true purity."
import time
import numpy as np
from engine.core import local_min, random_state, normalize


def search(rng, budget_s, log):
    t0, out, n = time.time(), [], 0
    P, psi = local_min(random_state(rng))
    cur = (P, psi); out.append(cur)
    sigma = 0.3
    points = np.arange(5)
    while time.time() - t0 < budget_s:
        if n % 2:
            slope = rng.integers(6)
            offset = rng.integers(5)
            line = 5 * points + (slope * points + offset) % 5 if slope < 5 else 5 * offset + points
            seed = cur[1].copy()
            seed[line] *= np.exp(1j * rng.uniform(-np.pi, np.pi))
        else:
            kick = rng.normal(size=25) + 1j * rng.normal(size=25)
            seed = normalize(cur[1] + sigma * kick / np.linalg.norm(kick))
        P2, psi2 = local_min(seed, gtol=1e-10, maxiter=3000)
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
