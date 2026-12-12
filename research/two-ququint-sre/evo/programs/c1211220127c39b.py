NAME = "c1211220127c39b"
PARENT = "c12112155493975"
IDEA = "swap-invariant orbit ansatz optimized first, then released to unrestricted full-space polishing"
import time
import numpy as np
from engine.core import local_min, random_state, normalize, purity


def _ansatz(z):
    """Coordinates for a Clifford-like swap-invariant subspace."""
    q = np.arange(5)
    x1, x2 = np.meshgrid(q, q, indexing="ij")
    k = 2*np.pi/5
    csum = np.cos(k*x1) + np.cos(k*x2)
    ssum = np.sin(k*x1) + np.sin(k*x2)
    cdiff = np.cos(k*(x1-x2))
    sprod = np.sin(k*x1)*np.sin(k*x2)
    cprod = np.cos(k*x1)*np.cos(k*x2)
    a = z[0]*csum + z[1]*ssum + z[2]*cdiff + z[3]*sprod + z[4]*cprod
    ph = (z[5]*csum + z[6]*ssum + z[7]*cdiff + z[8]*sprod +
          z[9]*cprod + z[10]*(x1+x2) + z[11]*x1*x2)
    return normalize(np.exp(0.7*a + 1j*ph).ravel())


def search(rng, budget_s, log):
    t0, out = time.time(), []
    pop = rng.normal(0, 2.0, size=(20, 12))
    for _ in range(7):
        vals = np.array([purity(_ansatz(z)) for z in pop])
        elite = pop[np.argsort(vals)[:6]]
        trial = []
        for i in range(len(pop)):
            ids = rng.choice(len(pop), 3, replace=False)
            mutant = pop[ids[0]] + 0.8*(pop[ids[1]] - pop[ids[2]])
            mask = rng.random(12) < 0.8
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
