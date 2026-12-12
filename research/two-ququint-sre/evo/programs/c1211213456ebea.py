NAME = "c1211213456ebea"
PARENT = "seed-basin"
IDEA = "Alternate isotropic kicks with Schmidt-spectrum reshaping in the current minimum's Schmidt bases."
import time
import numpy as np
from engine.core import local_min, random_state, normalize


def search(rng, budget_s, log):
    t0, out, n = time.time(), [], 0
    P, psi = local_min(random_state(rng))
    cur = (P, psi); out.append(cur)
    sigma = 0.3
    while time.time() - t0 < budget_s:
        if n % 2:
            left, spectrum, right = np.linalg.svd(cur[1].reshape(5, 5))
            target = np.sqrt(rng.dirichlet(np.full(5, 0.3)))
            mix = rng.uniform(0.25, 1.0)
            spectrum = (1 - mix) * spectrum + mix * target
            proposal = ((left * spectrum) @ right).ravel()
        else:
            kick = rng.normal(size=25) + 1j * rng.normal(size=25)
            proposal = cur[1] + sigma * kick / np.linalg.norm(kick)
        P2, psi2 = local_min(normalize(proposal), gtol=1e-10, maxiter=3000)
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
