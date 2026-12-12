NAME = "c1211215108e0b4"
PARENT = "seed-basin"
IDEA = "basin hopping plus homotopy moves: interpolate phase-aligned between Alltop/archived minima and polish path points"
import time
import numpy as np
from engine.core import local_min, random_state, normalize


def search(rng, budget_s, log):
    t0, out, n = time.time(), [], 0
    P, psi = local_min(random_state(rng))
    cur = (P, psi); out.append(cur)
    sigma = 0.3
    from engine.core import alltop_f25, purity
    arch = [alltop_f25()] if callable(alltop_f25) else [normalize(np.asarray(alltop_f25, complex))]
    while time.time() - t0 < budget_s:
        if n % 3 == 2:
            # homotopy between two archived minima (random phase alignment), polish path points
            a = arch[rng.integers(len(arch))]
            b = out[rng.integers(len(out))][1]
            ov = np.vdot(a, b)
            b = b * np.exp(-1j * np.angle(ov)) if abs(ov) > 1e-9 else b
            t = rng.uniform(0.15, 0.85)
            P2, psi2 = local_min(normalize((1 - t) * a + t * b + 0.02 * (rng.normal(size=25) + 1j * rng.normal(size=25))), gtol=1e-10, maxiter=3000)
            out.append((P2, psi2)); n += 1
            if len(arch) < 12 and all(abs(np.vdot(psi2, x)) < 0.99 for x in arch):
                arch.append(psi2)
            continue
        kick = rng.normal(size=25) + 1j * rng.normal(size=25)
        P2, psi2 = local_min(normalize(cur[1] + sigma * kick / np.linalg.norm(kick)), gtol=1e-10, maxiter=3000)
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
