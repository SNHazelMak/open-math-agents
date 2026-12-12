NAME = "c121121461077e0"
PARENT = "seed-basin"
IDEA = "seed local optimization with random finite-field phase-polynomial and amplitude-modulated states before basin hopping"
import time
import numpy as np
from engine.core import local_min, random_state, normalize


def search(rng, budget_s, log):
    t0, out, n = time.time(), [], 0
    # Polynomial-phase states are a cheap structured family distinct from
    # Gaussian multistarts; modulating their amplitudes probes nearby strata.
    def poly_seed():
        a, b, c, d, e, f = rng.integers(0, 5, 6)
        z = np.empty(25, complex)
        for x1 in range(5):
            for x2 in range(5):
                q = (a*x1**3 + b*x2**3 + c*x1*x1*x2 +
                     d*x1*x2*x2 + e*x1*x1 + f*x2*x2) % 5
                amp = np.exp(rng.normal(0.0, 0.45))
                z[5*x1 + x2] = amp * np.exp(2j*np.pi*q/5)
        return normalize(z)

    seeds = [poly_seed() for _ in range(8)] + [random_state(rng) for _ in range(2)]
    P, psi = min((local_min(s, gtol=1e-10, maxiter=2500) for s in seeds),
                 key=lambda q: q[0])
    cur = (P, psi); out.append(cur)
    sigma = 0.45
    while time.time() - t0 < budget_s:
        if rng.random() < 0.25:
            proposal = poly_seed()
        else:
            kick = rng.normal(size=25) + 1j * rng.normal(size=25)
            proposal = normalize(cur[1] + sigma * kick / np.linalg.norm(kick))
        P2, psi2 = local_min(proposal, gtol=1e-10, maxiter=3000)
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
