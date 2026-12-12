NAME = "c1211214610f9a9"
PARENT = "c12112137371770"
IDEA = "quadratic/cubic phase-polynomial seeds with random support amplitudes over F_5^2, noise-perturbed, added to tunneling crossover"
import time
import numpy as np
from engine.core import local_min, random_state


def phase_seed(rng):
    x1, x2 = np.divmod(np.arange(25), 5)
    c = rng.integers(0, 5, 10)
    ph = (c[0]*x1*x1 + c[1]*x1*x2 + c[2]*x2*x2 + c[3]*x1 + c[4]*x2 + c[5]*x1**3 + c[6]*x2**3 + c[7]*x1*x1*x2 + c[8]*x1*x2*x2)
    amp = np.exp(rng.normal(0, 0.3, 25) * (c[9] % 2))
    psi = amp * np.exp(2j*np.pi*ph/5) + 0.05*random_state(rng)
    return psi / np.linalg.norm(psi)


def search(rng, budget_s, log):
    t0, out, n = time.time(), [], 0
    while time.time() - t0 < budget_s:
        seed = random_state(rng)
        if n % 2 == 1:
            seed = phase_seed(rng)
        P, psi = local_min(seed, gtol=1e-10, maxiter=3000)
        out.append((P, psi)); n += 1
        # Cross the basin boundary by homotopy-like blends, then polish on P itself.
        for alpha in (0.18, 0.38, 0.62):
            if time.time() - t0 >= budget_s:
                break
            trial = (1.0 - alpha) * psi + alpha * random_state(rng)
            q, state = local_min(trial, gtol=1e-10, maxiter=1800)
            out.append((q, state)); n += 1
        if n % 20 == 0:
            log(best=min(o[0] for o in out), restarts=n, n_eval=n)
    out.sort(key=lambda o: o[0])
    log(best=out[0][0], restarts=n, n_eval=n)
    return [o[1] for o in out[:200]]

