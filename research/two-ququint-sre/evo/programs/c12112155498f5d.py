NAME = "c12112155498f5d"
PARENT = "seed-multistart"
IDEA = "deflation: after each polished minimum, re-seed starts as perturbed copies of already-found basins (escape repulsion) and keep only 49/625-free exploration"
import time
import numpy as np
from engine.core import local_min, random_state


BASIN_TOL = 1e-6


def _perturb(rng, psi, amp):
    d = rng.normal(size=psi.shape) + 1j * rng.normal(size=psi.shape)
    v = psi + amp * d
    return v / np.linalg.norm(v)


def search(rng, budget_s, log):
    t0, out, n = time.time(), [], 0
    deflect = []  # distinct local-minimum states already found (repelled)
    while time.time() - t0 < budget_s:
        # alternate fresh Haar starts with escapes from already-found basins
        if deflect and n % 2 == 1:
            base = deflect[rng.integers(len(deflect))]
            start = _perturb(rng, base, rng.uniform(0.5, 1.5))
        else:
            start = random_state(rng)
        P, psi = local_min(start, gtol=1e-10, maxiter=3000)
        out.append((P, psi)); n += 1
        if not any(abs(P - q) <= BASIN_TOL for q, _ in deflect):
            deflect.append((P, psi))
        if n % 20 == 0:
            log(best=min(o[0] for o in out), restarts=n, n_eval=n)
    out.sort(key=lambda o: o[0])
    log(best=out[0][0], restarts=n, n_eval=n)
    return [o[1] for o in out[:200]]
