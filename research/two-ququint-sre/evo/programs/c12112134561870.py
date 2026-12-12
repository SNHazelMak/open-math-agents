NAME = "c12112134561870"
PARENT = "seed-multistart"
IDEA = "mix random starts with phase-polynomial (quadratic/cubic over F5) seeds and basin-hopping kicks from best minima"
import time
import numpy as np
from engine.core import local_min, random_state


def search(rng, budget_s, log):
    t0, out, n = time.time(), [], 0
    while time.time() - t0 < budget_s:
        k = n % 3
        if k == 0 or not out:
            s0 = random_state(rng)
        elif k == 1:
            x1, x2 = np.divmod(np.arange(25), 5)
            c = rng.integers(0, 5, 8)
            ph = (c[0]*x1*x1 + c[1]*x1*x2 + c[2]*x2*x2 + c[3]*x1**3 + c[4]*x2**3 + c[5]*x1*x1*x2 + c[6]*x1*x2*x2) % 5
            s0 = np.exp(2j*np.pi*ph/5) * (1 + 0.5*rng.standard_normal(25))
            s0 = s0 / np.linalg.norm(s0)
        else:
            b = out[int(rng.integers(0, min(len(out), 10)))][1]
            s0 = b + 0.4*(rng.standard_normal(25)+1j*rng.standard_normal(25))/5
            s0 = s0 / np.linalg.norm(s0)
        P, psi = local_min(s0, gtol=1e-10, maxiter=3000)
        out.append((P, psi)); n += 1
        if n % 20 == 0:
            log(best=min(o[0] for o in out), restarts=n, n_eval=n)
    out.sort(key=lambda o: o[0])
    log(best=out[0][0], restarts=n, n_eval=n)
    return [o[1] for o in out[:200]]


