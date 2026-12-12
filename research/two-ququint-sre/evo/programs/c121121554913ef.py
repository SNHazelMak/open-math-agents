NAME = "c121121554913ef"
PARENT = "seed-basin"
IDEA = "Alternate adaptive basin hops with lowest-purity geodesic probes from archived distinct minima."
import time
import numpy as np
from engine.core import local_min, random_state, normalize, purity


def search(rng, budget_s, log):
    deadline = time.monotonic() + budget_s
    archive, n = {}, 0
    if time.monotonic() >= deadline:
        return []
    P, psi = local_min(random_state(rng))
    cur = archive[round(P, 8)] = (P, psi)
    sigma = 0.3
    while time.monotonic() < deadline:
        tunnel = n % 2 == 1
        if tunnel:
            _, anchor = list(archive.values())[rng.integers(len(archive))]
            angle = rng.uniform(0.35, 0.85)
            best, start = np.inf, anchor
            for _ in range(8):
                tangent = random_state(rng)
                tangent = normalize(tangent - np.vdot(anchor, tangent) * anchor)
                for sign in (-1, 1):
                    probe = np.cos(angle) * anchor + sign * np.sin(angle) * tangent
                    value = purity(probe)
                    if value < best:
                        best, start = value, probe
        else:
            start = normalize(cur[1] + sigma * random_state(rng))
        if time.monotonic() >= deadline:
            break
        P2, psi2 = local_min(start, gtol=1e-10, maxiter=3000)
        key = round(P2, 8)
        if key not in archive or P2 < archive[key][0]:
            archive[key] = (P2, psi2)
        n += 1
        improved = P2 < cur[0] - 1e-12
        if improved:
            cur = (P2, psi2)
        elif not tunnel and rng.random() < 0.05 and time.monotonic() < deadline:
            cur = local_min(random_state(rng))
            archive.setdefault(round(cur[0], 8), cur)
        if not tunnel:
            sigma = float(np.clip(sigma * (0.9 if improved else 1.1), 0.05, 1.5))
        if n % 20 == 0:
            log(best=min(o[0] for o in archive.values()), restarts=n, sigma=sigma, n_eval=n)
    return [psi for _, psi in sorted(archive.values(), key=lambda o: o[0])[:200]]
