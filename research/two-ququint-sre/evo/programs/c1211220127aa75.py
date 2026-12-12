NAME = "c1211220127aa75"
PARENT = "c12112155493975"
IDEA = "Interleave Fourier-DE seeds with Haar-Schmidt seeds spanning nearly flat spectra at ranks two through five"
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


def _schmidt_seed(rng, rank):
    def basis():
        matrix = rng.normal(size=(5, rank)) + 1j * rng.normal(size=(5, rank))
        q, r = np.linalg.qr(matrix)
        return q * np.exp(1j * np.angle(np.diag(r)))

    weights = rng.dirichlet(np.full(rank, 10.0))
    return ((basis() * np.sqrt(weights)) @ basis().T).ravel()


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
    seeds = []
    for i, z in enumerate(pop[:8]):
        seeds.extend((_ansatz(z), _schmidt_seed(rng, 2 + i % 4)))
    seeds.extend(random_state(rng) for _ in range(3))
    for seed in seeds:
        if time.time() - t0 >= budget_s:
            break
        out.append(local_min(seed, gtol=1e-10, maxiter=2500))
        if len(out) == 1 or len(out) % 5 == 0:
            log(best=min(o[0] for o in out), restarts=len(out), n_eval=len(out))
    out.sort(key=lambda o: o[0])
    return [o[1] for o in out[:200]]
