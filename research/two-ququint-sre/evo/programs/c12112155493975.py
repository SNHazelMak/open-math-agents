NAME = "c12112155493975"
PARENT = "seed-basin"
IDEA = "reduced differential-evolution population over smooth amplitude/phase Fourier ansatzes, followed by full-space polishing"
import time
import numpy as np
from engine.core import local_min, random_state, normalize, purity


def _ansatz(z):
    """Ten real coordinates controlling separable low-frequency amplitude and phase."""
    q = np.arange(5)
    x1, x2 = np.meshgrid(q, q, indexing="ij")
    a1 = z[0] * np.cos(2*np.pi*x1/5) + z[1] * np.sin(2*np.pi*x1/5)
    a2 = z[2] * np.cos(2*np.pi*x2/5) + z[3] * np.sin(2*np.pi*x2/5)
    ph = (z[4] * x1 + z[5] * x2 + z[6] * x1*x2 +
          z[7] * x1*x1 + z[8] * x2*x2 + z[9] * np.sin(2*np.pi*(x1+x2)/5))
    return normalize(np.exp(0.7*(a1+a2) + 1j*ph).ravel())


def search(rng, budget_s, log):
    t0, out = time.time(), []
    pop = rng.normal(0, 2.2, size=(18, 10))
    for _ in range(7):
        vals = np.array([purity(_ansatz(z)) for z in pop])
        elite = pop[np.argsort(vals)[:6]]
        trial = []
        for i in range(len(pop)):
            ids = rng.choice(len(pop), 3, replace=False)
            mutant = pop[ids[0]] + 0.8*(pop[ids[1]] - pop[ids[2]])
            mask = rng.random(10) < 0.8
            cand = np.where(mask, mutant, pop[i])
            trial.append(cand if purity(_ansatz(cand)) < vals[i] else pop[i])
        pop = np.vstack([elite, trial])
        if time.time() - t0 > budget_s * 0.35:
            break
    seeds = [_ansatz(z) for z in pop]
    seeds += [random_state(rng) for _ in range(3)]
    for seed in seeds[:min(20, len(seeds))]:
        if time.time() - t0 >= budget_s:
            break
        out.append(local_min(seed, gtol=1e-10, maxiter=2500))
    log(best=min(o[0] for o in out), restarts=len(out), n_eval=len(out))
    out.sort(key=lambda o: o[0])
    return [o[1] for o in out[:200]]
