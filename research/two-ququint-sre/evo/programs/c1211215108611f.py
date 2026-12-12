NAME = "c1211215108611f"
PARENT = "seed-basin"
IDEA = "deflation: kicks are projected orthogonal to all already-found local minima (repelling known basins) and a kick landing in a known basin is penalised by enlarging sigma"
import time
import numpy as np
from engine.core import local_min, random_state, normalize


def search(rng, budget_s, log):
    t0, out, n = time.time(), [], 0
    P, psi = local_min(random_state(rng))
    cur = (P, psi); out.append(cur)
    known = [(P, psi)]
    sigma = 0.3
    while time.time() - t0 < budget_s:
        kick = rng.normal(size=25) + 1j * rng.normal(size=25)
        # deflation: remove the component of the kick along previously found minima
        basis = np.array([k[1] for k in known[-12:]]).T
        q, _ = np.linalg.qr(basis)
        kick = kick - q @ (q.conj().T @ kick)
        kick = kick / (np.linalg.norm(kick) + 1e-300)
        P2, psi2 = local_min(normalize(cur[1] + sigma * kick), gtol=1e-10, maxiter=3000)
        out.append((P2, psi2)); n += 1
        if all(abs(P2 - k[0]) > 1e-7 for k in known):
            known.append((P2, psi2))
        if P2 < cur[0] - 1e-12:
            cur = (P2, psi2)
        elif rng.random() < 0.05:
            cur = local_min(random_state(rng))
            known.append(cur)
        sigma = float(np.clip(sigma * (1.1 if P2 >= cur[0] - 1e-12 else 0.9), 0.05, 1.5))
        if n % 20 == 0:
            log(best=min(o[0] for o in out), restarts=n, sigma=sigma, n_eval=n)
    out.sort(key=lambda o: o[0])
    return [o[1] for o in out[:200]]
