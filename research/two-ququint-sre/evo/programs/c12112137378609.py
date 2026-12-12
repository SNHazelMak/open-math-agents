NAME = "c12112137378609"
PARENT = "seed-basin"
IDEA = "basin hopping with subspace saddle-escape kicks: every other kick is a large perturbation confined to a random 2-dim complex subspace orthogonal-ish to the current minimum, re-polished on the true P"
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
            # saddle-escape: confine kick to a random 2-dim complex subspace, larger amplitude
            B = rng.normal(size=(25, 2)) + 1j * rng.normal(size=(25, 2))
            Q, _ = np.linalg.qr(B)
            kick = Q @ (rng.normal(size=2) + 1j * rng.normal(size=2))
            s = 2.0 * sigma
        else:
            s = sigma
        P2, psi2 = local_min(normalize(cur[1] + s * kick / np.linalg.norm(kick)), gtol=1e-10, maxiter=3000)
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
