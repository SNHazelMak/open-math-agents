NAME = "s_multistart"
PARENT = None
IDEA = "baseline: random complex Gaussian starts + L-BFGS polish of P/|psi|^8"
import time
import numpy as np
from engine.core import local_min, random_state


def search(rng, budget_s, log):
    t0, out, n = time.time(), [], 0
    while time.time() - t0 < budget_s:
        P, psi = local_min(random_state(rng), gtol=1e-10, maxiter=3000)
        out.append((P, psi)); n += 1
        if n % 20 == 0:
            log(best=min(o[0] for o in out), restarts=n, n_eval=n)
    out.sort(key=lambda o: o[0])
    log(best=out[0][0], restarts=n, n_eval=n)
    return [o[1] for o in out[:200]]
