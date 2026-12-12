NAME = "c1211220127e12d"
PARENT = "c121121373785c3"
IDEA = "Differential-evolution population search over real amplitude vectors (DE/rand/1/bin on R^50 with normalized objective), periodically polishing elite members by local_min before a final true-purity polish."
import time
import numpy as np
from engine.core import value_and_grad, local_min, to_x


def search(rng, budget_s, log):
    t0 = time.time()
    dim, NP = 50, 40
    deadline = t0 + 0.75 * budget_s

    def to_psi(x):
        psi = x[:25] + 1j * x[25:]
        return psi / np.linalg.norm(psi)

    def f(x):
        return value_and_grad(to_x(to_psi(x)))[0]

    pop = rng.normal(size=(NP, dim))
    fit = np.array([f(p) for p in pop])
    out, gen = [], 0
    while time.time() < deadline:
        for i in range(NP):
            if time.time() >= deadline:
                break
            a, b, c = rng.choice(NP, 3, replace=False)
            mutant = pop[a] + 0.6 * (pop[b] - pop[c])
            cross = rng.random(dim) < 0.9
            cross[rng.integers(dim)] = True
            trial = np.where(cross, mutant, pop[i])
            ft = f(trial)
            if ft <= fit[i]:
                pop[i], fit[i] = trial, ft
        gen += 1
        if gen % 15 == 0:
            # Polish the current elite so distinct basins are tracked and returned.
            for j in np.argsort(fit)[:2]:
                if time.time() >= deadline:
                    break
                P, psi = local_min(to_psi(pop[j]), gtol=1e-10)
                out.append((P, psi))
            log(best=min([o[0] for o in out], default=float(fit.min())), n_eval=gen)
    # Polish the remaining elite (and at least one state) with the remaining time.
    for j in np.argsort(fit)[:5]:
        if out and time.time() >= t0 + 0.9 * budget_s:
            break
        P, psi = local_min(to_psi(pop[j]), gtol=1e-10)
        out.append((P, psi))
    out.sort(key=lambda o: o[0])
    return [o[1] for o in out[:200]]
