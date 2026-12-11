"""Graph-basis syndrome matchings with a hard maximally mixed half cut."""

import itertools
import math
import os
import time

import numpy as np
from scipy.optimize import least_squares, minimize

from strategies.r4s2 import _Graph, _prime_power

NAME = "c12101304479095"
PARENT = "c12101242281150"
IDEA = "Occasionally flip a random subset of branch signs without changing the matching, then refit phases to explore a different interference basin."

# Exact edge vectors from the two r4s2 graph_end records, not saved tensors.
_NEAR_GRAPHS = {4: (
    (0, 3, 3, 0, 3, 3, 0, 3, 3, 2, 0, 0, 0, 0, 2, 2, 3, 2, 3, 2, 2, 1, 0, 3, 2, 0, 1, 0),
    (1, 2, 0, 1, 2, 3, 3, 1, 3, 1, 0, 2, 3, 1, 1, 2, 2, 3, 1, 1, 1, 1, 0, 3, 0, 3, 3, 3),
)}


def _digits(count, width, q):
    return (np.arange(count)[:, None] // q**np.arange(width - 1, -1, -1)) % q


class _Codes:
    def __init__(self, graph, edges, defects, chosen):
        self.graph, self.edges = graph, edges
        self.n, self.q = graph.size, graph.q
        self.bad = chosen
        self.sides = graph.problem.cuts[chosen]
        self.defect = int(defects[chosen])
        self.m = self.q**self.defect
        self.digits = _digits(self.m, self.defect, self.q)
        f = graph.fields[0]
        self.add, self.mul = np.asarray(f.add_t), np.asarray(f.mul_t)
        self.neg = np.asarray(f.neg)
        tr, power = np.zeros(f.q, dtype=int), np.arange(f.q)
        for _ in range(f.k):
            tr = self.add[tr, power]
            other = power
            for _ in range(f.p - 1):
                other = self.mul[other, power]
            power = other
        roots = np.array([1., -1.], dtype=complex) if f.p == 2 else np.exp(2j*np.pi*np.arange(f.p)/f.p)
        self.char = roots[tr]
        adj = graph.adjacency(edges[None])[0]
        self.lookups = []
        for i, (left, right) in enumerate(graph.problem.cuts):
            if i == chosen:
                continue
            cross = adj[np.ix_(left, right)]
            vals, encoding = self._image(cross)
            order = np.argsort(vals, kind="stable")
            ids = np.unique(vals[order])
            self.lookups.append((i, left, right, self.q**np.arange(len(left)-1, -1, -1), encoding,
                                 ids, order.reshape(len(ids), -1), _digits(len(vals), len(left), self.q)))
        pivots = []
        for left, right in (self.sides, self.sides[::-1]):
            vals, _ = self._image(adj[np.ix_(left, right)])
            kernel = _digits(len(vals), len(left), self.q)[vals == 0]
            pivots.append([tuple(np.asarray(left)[list(ii)])
                           for ii in itertools.combinations(range(len(left)), self.defect)
                           if len(np.unique(kernel[:, ii], axis=0)) == self.m])
        self.pivots = list(itertools.product(*pivots))
        self.a, self.b = np.indices((self.m, self.m)).reshape(2, -1)

    def _image(self, cross):
        left, right = cross.shape
        h = _digits(self.q**left, left, self.q)
        d = np.zeros((len(h), right), dtype=int)
        for i in range(left):
            d = self.add[d, self.mul[h[:, i, None], cross[i]]]
        encoding = self.q**np.arange(right-1, -1, -1)
        return d @ encoding, encoding

    def shifts(self, matching, coords):
        labels = np.zeros((self.m, self.n), dtype=int)
        labels[:, coords[0]] = self.digits
        labels[:, coords[1]] = self.digits[matching]
        return labels

    def state(self, matching, coords, theta):
        points = _digits(self.q**self.n, self.n, self.q)
        envelope = np.zeros(len(points), dtype=complex)
        labels = self.shifts(matching, coords)
        for lab, coeff in zip(labels, np.exp(1j*theta) / math.sqrt(self.m)):
            dot = np.zeros(len(points), dtype=int)
            for j in np.flatnonzero(lab):
                dot = self.add[dot, self.mul[lab[j], points[:, j]]]
            envelope += coeff * self.char[dot]
        return self.graph.state(self.edges) * envelope.reshape(self.graph.problem.shape)

    def residual(self, matching, coords):
        """Parseval on the cut row coordinate, binning terms by (shift, frequency)."""
        labels = self.shifts(matching, coords)
        delta = self.add[labels[self.b], self.neg[labels[self.a]]]
        records, constants, group_cuts = [], np.zeros(len(self.graph.problem.cuts)), []
        ngroups = 0
        for cut, left, right, lcode, rcode, keys, order, shifts in self.lookups:
            encoded = delta[:, right] @ rcode
            places = np.minimum(np.searchsorted(keys, encoded), len(keys)-1)
            rows = np.flatnonzero(keys[places] == encoded)
            h = order[places[rows]].ravel()
            rows = np.repeat(rows, order.shape[1])
            x = self.neg[delta[rows][:, left]] @ lcode
            valid = (h != 0) | (x != 0)
            h, rows, x = h[valid], rows[valid], x[valid]
            if not len(h):
                continue
            _, groups, count = np.unique(h * self.q**len(left) + x, return_inverse=True, return_counts=True)
            constants[cut] += np.count_nonzero(count == 1) / self.m**2
            multi = count[groups] > 1
            if not np.any(multi):
                continue
            h, rows, groups = h[multi], rows[multi], groups[multi]
            a, b = self.a[rows], self.b[rows]
            chars = np.zeros(len(h), dtype=int)
            for j, l in enumerate(left):
                chars = self.add[chars, self.mul[labels[a, l], shifts[h, j]]]
            renumber = (count > 1).cumsum() - 1 + ngroups
            ngroups += int(np.count_nonzero(count > 1))
            records.append((renumber[groups], a, b, self.char[chars] / self.m))
            group_cuts.extend([cut] * (ngroups - len(group_cuts)))
        return _Residual(records, constants, np.asarray(group_cuts, dtype=int), self.m)


class _Residual:
    def __init__(self, terms, constants, cuts, m):
        self.constant, self.cuts, self.m = constants, cuts, m
        if terms:
            self.group, self.a, self.b, self.coeff = [np.concatenate(xs) for xs in zip(*terms)]
        else:
            self.group = self.a = self.b = np.empty(0, dtype=int)
            self.coeff = np.empty(0, dtype=complex)

    def evaluate(self, theta):
        z = self.coeff * np.exp(1j*(theta[self.a] - theta[self.b]))
        real = np.bincount(self.group, weights=z.real, minlength=len(self.cuts))
        imag = np.bincount(self.group, weights=z.imag, minlength=len(self.cuts))
        return z, real, imag

    def errors_sq(self, real, imag):
        return self.constant + np.bincount(self.cuts, weights=real**2 + imag**2, minlength=len(self.constant))

    def loss(self, theta):
        z, real, imag = self.evaluate(theta)
        u = self.errors_sq(real, imag)
        temperature = getattr(self, "temperature", .06)
        soft = np.exp((u-u.max())/temperature)
        w = 1 + len(u)*soft/soft.sum()
        d = 2*w[self.cuts[self.group]] * (imag[self.group]*z.real-real[self.group]*z.imag)
        grad = (np.bincount(self.a, weights=d, minlength=self.m)
                - np.bincount(self.b, weights=d, minlength=self.m))
        value = u.sum() + len(u)*(u.max() + temperature*np.log(soft.mean()))
        return value, grad, u

    def lm(self, theta):
        z, real, imag = self.evaluate(theta)
        jac = np.zeros((len(self.cuts), self.m), dtype=complex)
        np.add.at(jac, (self.group, self.a), 1j*z)
        np.add.at(jac, (self.group, self.b), -1j*z)
        return np.r_[real, imag], np.r_[jac.real[:, 1:], jac.imag[:, 1:]]


class _GraphPool:
    def __init__(self, graph, rng, catalog):
        self.graph, self.rng = graph, rng
        self.catalog = list(catalog)
        self.population = rng.integers(graph.q, size=(96, len(graph.a)), dtype=np.uint8)
        self.iteration = 0

    def batch(self):
        g, r = self.graph, self.rng
        population = self.population
        cat = self.catalog.pop() if self.catalog else None
        if cat is not None:
            population[0] = cat
        defects = g.defects(population)
        bad = np.count_nonzero(defects, axis=1)
        costs = np.where(bad == 0, 2, bad)*(defects.shape[1]+1) + defects.sum(axis=1)
        rows = np.argsort(costs + r.random(len(costs))*.2)
        chosen = [0] if cat is not None else []
        chosen.extend(i for i in rows if 0 < bad[i] and i not in chosen)
        elite = population[rows[:8]].copy()
        self.population = np.repeat(elite, 12, axis=0)
        for j in range(2):
            ids = np.flatnonzero((np.arange(96)%12 > 2*j) & (np.arange(96)%12 != 0))
            col = r.integers(len(g.a), size=len(ids))
            self.population[ids, col] = (self.population[ids, col].astype(int)
                                         + r.integers(1, g.q, size=len(ids))) % g.q
        self.population[-20:] = r.integers(g.q, size=(20, len(g.a)), dtype=np.uint8)
        self.iteration += 1
        return [(population[i].copy(), defects[i].copy()) for i in chosen[:8]]


def _affine(code, matching):
    f = code.graph.fields[0]
    p = f.p
    index = _digits(code.m, code.defect*f.k, p)
    pred = np.broadcast_to(code.digits[matching[0]], code.digits.shape).copy()
    for j in range(index.shape[1]):
        unit = p**(index.shape[1]-j-1)
        col = code.add[code.digits[matching[unit]], code.neg[pred[0]]]
        pred = code.add[pred, code.mul[index[:, j, None], col]]
    return np.array_equal(pred, code.digits[matching])


def _matching(code, rng, near_affine=False):
    if near_affine:
        p = code.graph.fields[0].p
        width = code.defect*code.graph.fields[0].k
        a = _digits(code.m, width, p)
        for _ in range(2*width):
            j, k = rng.choice(width, size=2, replace=False)
            a[:, j] = (a[:, j] + rng.integers(1, p)*a[:, k]) % p
        a = (a + rng.integers(p, size=width)) % p
        matching = a @ p**np.arange(width-1, -1, -1)
    else:
        matching = rng.permutation(code.m)
    return _leave_affine(code, rng, matching)


def _leave_affine(code, rng, matching):
    # With few branches, phase fitting alone can leave the quadratic ansatz.
    while code.m >= 8 and _affine(code, matching):
        a, b = rng.choice(code.m, size=2, replace=False)
        matching[a], matching[b] = matching[b], matching[a]
    return matching


class _Stop(Exception):
    pass


def search(problem, rng, budget_s, log):
    if not _prime_power(problem.d) or problem.n < 2:
        return None
    start = time.perf_counter()
    end = start + budget_s
    graph = _Graph(problem, "field", problem.d)
    catalog = ([] if os.getenv("AME_NO_SEED") == "1" else
               [x for x in _NEAR_GRAPHS.get(graph.q, ()) if len(x) == len(graph.a)])
    rng.shuffle(catalog)
    pool = _GraphPool(graph, rng, catalog)
    best = None
    besterr = math.inf
    last_log = -math.inf
    restart = completed = step = 0
    seen = set()
    nominal = max(120., budget_s/(max(1, int(budget_s//120))))
    while time.perf_counter() < end:
        seeds = pool.batch()
        if best is not None and time.perf_counter() - last_log >= 3.:
            log({"phase": "graph_pool", "restart": restart, "generation": pool.iteration,
                 "max_err": besterr, "grad_norm": None})
            last_log = time.perf_counter()
        for edges, defects in seeds:
            if time.perf_counter() >= end:
                break
            bad = np.flatnonzero(defects)
            if not len(bad):
                continue
            for cut in rng.permutation(bad[defects[bad] == defects[bad].min()]):
                key = (edges.tobytes(), int(cut))
                if key not in seen and graph.q**int(defects[cut]) <= 32:
                    break
            else:
                continue
            seen.add(key)
            code = _Codes(graph, edges, defects, int(cut))
            if not code.pivots:
                continue
            restart += 1
            base = time.perf_counter()
            # Keep target trajectories long; small validations can screen new graphs promptly.
            stop = min(end, base + nominal) if budget_s >= 120 else end
            log({"phase": "graph", "restart": restart, "graph_edges": edges.tolist(),
                 "selected_cut": int(cut), "rank_deficits": defects.tolist(), "branches": code.m,
                 "previous_best_max_err": None if best is None else besterr, "grad_norm": None})
            coords = code.pivots[rng.integers(len(code.pivots))]
            matching = _matching(code, rng, near_affine=code.m >= 8)
            theta = rng.uniform(-np.pi, np.pi, size=code.m)
            chain = None
            trials = 0
            while time.perf_counter() < stop:
                step += 1
                model = code.residual(matching, coords)
                model.temperature = .012 + .10*math.exp(-trials/30.)
                aff = _affine(code, matching)
                theta -= theta[0]
                local = None
                start_error = None

                def keep(t, g, u, phase, force=False):
                    nonlocal best, besterr, last_log, local, start_error
                    e = math.sqrt(float(u.max()))
                    if start_error is None:
                        start_error = e
                    if local is None or e < local[0]:
                        local = (e, t.copy(), float(2*u.sum()), float(np.linalg.norm(g)))
                    if e < besterr:
                        besterr, best = e, (code, matching.copy(), coords, t.copy())
                    now = time.perf_counter()
                    if force or now-last_log >= 3.:
                        log({"phase": phase, "restart": restart, "step": step,
                             "max_err": e, "best_max_err": besterr, "A4_proxy": float(2*u.sum()),
                             "grad_norm": float(np.linalg.norm(g)), "affine": aff,
                             "singleton_lower_bound": math.sqrt(float(model.constant.max()))})
                        last_log = now

                def objective(v):
                    if time.perf_counter() >= stop:
                        raise _Stop
                    t = np.r_[0., v]
                    y, g, u = model.loss(t)
                    keep(t, g, u, "phase_lbfgs", local is None and trials == 0)
                    return y, g[1:]

                count = 0
                status = "time"
                try:
                    fit = minimize(objective, theta[1:], jac=True, method="L-BFGS-B",
                                   options={"maxiter": 120, "gtol": 1e-13, "ftol": 2e-15})
                    count = fit.nit
                    status = "converged" if fit.success else "iteration_limit"
                    if local[0] < 1e-4 and len(model.cuts)*2 >= code.m - 1:
                        def polish(v):
                            if time.perf_counter() >= stop:
                                raise _Stop
                            t = np.r_[0., v]
                            _, g, u = model.loss(t)
                            keep(t, g, u, "phase_lm")
                            return model.lm(t)

                        fit_lm = least_squares(lambda v: polish(v)[0], local[1][1:],
                                               jac=lambda v: polish(v)[1], method="lm",
                                               ftol=1e-14, xtol=1e-14, gtol=1e-14, max_nfev=30)
                        polish(fit_lm.x)
                except _Stop:
                    pass
                if local is None:
                    break
                trials += 1
                completed += status == "converged"
                e, t, proxy, gn = local
                if e < 2e-10 or trials == 1 or time.perf_counter() - last_log >= 3.:
                    log({"phase": "phase_end", "restart": restart, "step": step, "max_err": e,
                         "A4_proxy": proxy, "grad_norm": gn, "phase_start_err": start_error,
                         "affine": aff, "status": status, "iterations": int(count)})
                    last_log = time.perf_counter()
                if e < 2e-10:
                    stop = end = time.perf_counter()
                    break
                score = e + .05*math.sqrt(proxy/len(problem.cuts))
                temp = .012 + .12*math.exp(-(trials % 144)/27)
                if chain is None or score < chain[0] or rng.random() < math.exp(min(0., (chain[0]-score)/temp)):
                    chain = (score, matching.copy(), coords, t.copy())
                _, matching, coords, theta = chain
                matching = matching.copy()
                theta = theta.copy() + rng.normal(0, .35, code.m)
                if trials % 12 == 0:
                    matching = _matching(code, rng, near_affine=code.m >= 8 and trials % 48 != 0)
                    coords = code.pivots[rng.integers(len(code.pivots))]
                    theta = rng.uniform(-np.pi, np.pi, size=code.m)
                elif trials % 16 == 7 and best is not None and best[0] is code:
                    # Elitist re-anchor: jump back to this graph's best phase fit with a small phase kick.
                    matching, coords = best[1].copy(), best[2]
                    theta = best[3] + rng.normal(0, .15, code.m)
                elif trials % 5 == 0:
                    coords = code.pivots[rng.integers(len(code.pivots))]
                elif trials % 11 == 6 and code.m >= 6:
                    flipped = rng.choice(code.m, size=code.m // 3, replace=False)
                    theta[flipped] += np.pi
                elif trials % 9 == 4 and code.m >= 6:
                    # A coordinated permutation jump explores beyond single transpositions.
                    for _ in range(3):
                        a, b = rng.choice(code.m, size=2, replace=False)
                        matching[a], matching[b] = matching[b], matching[a]
                    matching = _leave_affine(code, rng, matching)
                else:
                    a, b = rng.choice(code.m, size=2, replace=False)
                    matching[a], matching[b] = matching[b], matching[a]
                    matching = _leave_affine(code, rng, matching)
                if budget_s < 120 and trials >= 24:
                    break
            log({"phase": "restart_end", "restart": restart, "trials": trials, "steps": step,
                 "converged_phase_fits": completed, "max_err": None if best is None else besterr,
                 "grad_norm": None, "status": ("hit" if besterr < 2e-10 else
                                               "time" if time.perf_counter() >= stop else "screened")})
            if budget_s >= 120 and catalog and time.perf_counter() < end:
                break
    if best is None:
        return None
    code, matching, coords, theta = best
    psi = code.state(matching, coords, theta)
    errs = problem.cut_errors(psi)
    predicted = np.sqrt(code.residual(matching, coords).loss(theta)[2])
    if np.max(np.abs(errs-predicted)) > 1e-8 or errs[code.bad] > 1e-9:
        raise ValueError("Fourier residual disagrees with independent cut check")
    log({"phase": "best", "restart": restart, "steps": step, "converged_phase_fits": completed,
         "max_err": float(errs.max()), "A4_proxy": float(2*np.dot(errs, errs)),
         "selected_cut_err": float(errs[code.bad]), "affine": _affine(code, matching), "grad_norm": None,
         "matching": matching.tolist(), "representatives": [list(map(int, x)) for x in coords]})
    return psi
