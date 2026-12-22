"""H12 deep: logical minimax, active epigraph refinement, and full releases."""
import faulthandler
import hashlib
import json
import math
import os
from pathlib import Path
import sys
import time

now = time.perf_counter
start = now()
dry = "--dry" in sys.argv
end = start + (60 if dry else 5400)
here = Path(__file__).resolve().parent
root = here.parents[2]
out = here / "dry" if dry else here
out.mkdir(exist_ok=True)
sys.stderr = sys.stdout = (out / "console.log").open("a", buffering=1)
faulthandler.enable(sys.stderr)
for var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
            "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[var] = "4"
sys.path[:0] = [str(root), str(root / "notes" / "cosci" / "0b78dd0f" / "pilot")]

import numpy as np
from scipy.optimize import minimize
from ptm import P, Pair, Code, sample, hexc, haar, smooth, perturb, pilot

rng = np.random.default_rng(12002)
threshold = 2*math.sqrt(3)-3-1e-9
stats = dict(samples={3: 0, 4: 0}, codes={3: 0, 4: 0}, alignments={3: 0, 4: 0},
             family={}, starts=0, polished=0, releases=[])
best = {}
if not dry and (out/"best_state.json").exists() and (out/"best_state.npy").exists():
    # Protect an earlier result without loading its amplitudes as a start.
    stats["best_state"] = json.loads((out/"best_state.json").read_text())["max_err"]
    best["best_state"] = stats["best_state"], None
leaders = {3: [], 4: []}
last = start-120


def log(event, file="progress", **fields):
    with (out / (file+".jsonl")).open("a") as f:
        print(json.dumps(dict(t=round(now()-start, 3), event=event, **fields)), file=f)


def save(name, obj):
    tmp = out / (name+".tmp")
    with tmp.open("wb") as f:
        if name.endswith(".npy"):
            np.save(f, obj, allow_pickle=False)
        else:
            f.write(json.dumps(obj).encode())
    os.replace(tmp, out / name)


def checkpoint(stage, force=False):
    global last
    if force or now()-last >= 90:
        last = now()
        save("summary.json", dict(stats, stage=stage, elapsed=last-start,
                                  top=[p.report() for k in leaders for p in leaders[k]]))
        log(stage, **stats)


def score(a, kind, params, expected=None):
    a = np.ascontiguousarray(a.reshape(P.shape), dtype=np.complex128)
    a = a/np.linalg.norm(a)
    err = P.metrics(a)["max_err"]
    assert np.isfinite(err)
    names = [n for n in ("best_state", kind) if err < best.get(n, (np.inf,))[0]]
    if err < threshold:
        names.insert(0, f"below_incumbent_{err:.17g}_{time.time_ns()}")
    for n in names:
        save(n+".npy", a)
        save(n+".json", dict(max_err=err, params=params, sha256=hashlib.sha256(a.tobytes()).hexdigest()))
        if not n.startswith("below"):
            best[n] = err, a
            stats[n] = err
        log("improved", name=n, max_err=err)
    if expected is not None:
        assert abs(expected-err) < 1e-10, (expected, err)
    return err


def consider(p, w, f):
    if f >= p.best**2:
        return
    p.best, p.W = math.sqrt(f), w.copy()
    if p.best < stats["family"].get(p.k, np.inf) or p.best < threshold:
        err = score(p.state(w), "best_family", p.report(), p.best)
        stats["family"][p.k] = min(err, stats["family"].get(p.k, np.inf))


def census(stop):
    pool = {3: [], 4: []}
    seen = {3: set(), 4: set()}
    for i in range(12 if dry else 12000):
        for k in pool:
            S, enumerator = sample(k, rng)
            c = Code(S)
            key = tuple(enumerator), c.signature()
            stats["samples"][k] += 1
            if key not in seen[k]:
                seen[k].add(key)
                c.prepare()
                if not pool[k]:
                    for j, cut in enumerate(pilot.CUTS):
                        assert pilot.cut_classes(c.S, c.x, c.z, cut) == c.A[j].tolist()
                pool[k].append(c)
                stats["codes"][k] += 1
                log("new", "census", k=k, i=i, generators=hexc(S), enumerator=enumerator)
            checkpoint("census")
        if now() >= stop:
            break
    checkpoint("census_done", True)
    return pool


def dot(a, b):
    return np.vdot(a, b).real


def descend(p, w, stages, stop):
    e, t, bw = p.evaluate(w)
    consider(p, w, e.max())
    for j, (beta, steps) in enumerate(stages):
        until = now()+(stop-now())/(len(stages)-j)
        history = []
        old = None
        for _ in range(steps):
            if now() >= until:
                break
            f, weights = smooth(e, beta)
            g = p.grad(w, weights, t, bw)
            if dot(g, g) < 1e-21:
                break
            # Limited-memory BFGS in the left-translated Lie algebra.
            if old is not None:
                y = g-old
                if dot(s, y) > 1e-16:
                    history = history[-8:]+[(s, y, 1/dot(s, y))]
            d = g.copy()
            coeff = []
            for a, b, rho in reversed(history):
                coeff.append(rho*dot(a, d))
                d -= coeff[-1]*b
            if history:
                a, b, rho = history[-1]
                d *= min(100., 1/(rho*dot(b, b)))
            for (a, b, rho), alpha in zip(history, reversed(coeff)):
                d += (alpha-rho*dot(b, d))*a
            eta = min(.5, .5/max(1e-15, np.linalg.norm(d)))
            while eta > 1e-12 and now() < until:
                s = -eta*d
                u, _, vh = np.linalg.svd(w+w@s)
                trial = u@vh
                data = p.evaluate(trial)
                if smooth(data[0], beta)[0] <= f+1e-4*dot(g, s):
                    break
                eta *= .5
            else:
                break
            old, w = g, trial
            e, t, bw = data
            consider(p, w, e.max())
            checkpoint("minimax")


def screen(pool, stop):
    # Interleave ranks; finish 500 distinct alignments per sampled code pair
    # except when the deadline interrupts the final block.
    for k in pool:
        rng.shuffle(pool[k])
    blocks = 0
    while now() < stop:
        k = (3, 4)[blocks % 2]
        codes = pool[k]
        i = blocks//2
        if i % len(codes) == 0:
            rng.shuffle(codes)
        u, v = codes[i % len(codes)], codes[(i+1) % len(codes)]
        if i % 10 == 9:
            v = u
        seen = set()
        while now() < stop and len(seen) < (3 if dry else 500):
            pi = rng.permutation(8)
            if tuple(pi) in seen:
                continue
            seen.add(tuple(pi))
            p = Pair(u, v, pi)
            descend(p, haar(p.K, rng), [(10, 5), (50, 4)], stop)
            stats["alignments"][k] += 1
            log("screen", "pairs", **p.params, surrogate=p.best)
            top = leaders[k]
            if len(top) < 36 or p.best < top[-1].best:
                top.append(p)
                top.sort(key=lambda q: q.best)
                del top[36:]
        blocks += 1
        log("block", k=k, count=len(seen), blocks=blocks)
        if dry and blocks == 2:
            break
    checkpoint("screen_done", True)


class Stop(Exception):
    pass


def polish(p, stop):
    # Refresh a reduced Cayley chart spanned by active cut gradients.
    # Always retain the best over ALL cuts, including omitted inequalities.
    eye = np.eye(p.K)
    for iteration in range(2 if dry else 30):
        if now() >= stop:
            break
        base = p.W
        e, t, bw = p.evaluate(base)
        active = np.flatnonzero(e >= e.max()-.015)
        unit = np.eye(35)[active]
        grads = np.array([p.grad(base, row, t, bw) for row in unit])
        matrix = grads.view(float).reshape(len(active), -1)
        _, singular, vt = np.linalg.svd(matrix, full_matrices=False)
        basis = np.ascontiguousarray(vt[singular > 1e-10])
        if not len(basis):
            break
        x = np.r_[np.zeros(len(basis)), e.max()]
        cache = None

        def evaluate(z):
            nonlocal cache
            if now() >= stop:
                raise Stop
            if cache is None or not np.array_equal(cache[0], z):
                h = (z[:-1]@basis).view(complex).reshape(eye.shape)
                b = np.linalg.inv(eye-.5*h)
                w = base@(2*b-eye)
                values, tr, prod = p.evaluate(w)
                consider(p, w, values.max())
                cache = z.copy(), values, w, tr, prod, b
            return cache

        def constraints(z):
            return z[-1]-evaluate(z)[1][active]

        def jac(z):
            _, _, w, tr, prod, b = evaluate(z)
            g = np.array([p.grad(w, row, tr, prod) for row in unit])
            pulled = np.ascontiguousarray(b@g@b.conj().T)
            return np.c_[-pulled.view(float).reshape(len(active), -1)@basis.T, np.ones(len(active))]

        try:
            if dry and iteration == 0:
                z = x+rng.normal(size=len(x))*.003
                d = rng.normal(size=len(x))
                delta = (constraints(z+1e-6*d)-constraints(z-1e-6*d))/2e-6-jac(z)@d
                log("chart_check", discrepancy=float(abs(delta).max()), k=p.k)
                assert abs(delta).max() < 1e-6
            minimize(lambda z: (z[-1], np.eye(1, len(z), len(z)-1)[0]), x, jac=True,
                     method="SLSQP", constraints=dict(type="ineq", fun=constraints, jac=jac),
                     bounds=[(-.04, .04)]*len(basis)+[(0, None)],
                     options=dict(maxiter=4 if dry else 25, ftol=1e-12))
        except Stop:
            break
        checkpoint("epigraph")
        if p.best**2 >= e.max()-1e-13:
            break
    stats["polished"] += 1


def deep(stop):
    ranked = sorted(leaders[3]+leaders[4], key=lambda p: p.best)
    # Equalize the short-screen bias between logical dimensions.
    rerank_end = now()+.12*(stop-now())
    for i, p in enumerate(ranked):
        until = now()+(rerank_end-now())/(len(ranked)-i)
        descend(p, p.W, [(8, 70), (40, 90), (200, 120)], until)
    finalists = []
    for k in leaders:
        leaders[k] = sorted(leaders[k], key=lambda p: p.best)[:(1 if dry else 10)]
        finalists.extend(leaders[k])
    units = sum(1 if p.k == 3 else 5 for p in finalists)
    for p in finalists:
        if now() >= stop:
            break
        cost = 1 if p.k == 3 else 5
        until = now()+(stop-now())*cost/units
        units -= cost
        train = now()+.84*(until-now())
        starts = [p.W]+[perturb(p.W, eps, rng) for eps in (.07, .25, .55)]
        starts.extend(haar(p.K, rng) for _ in range(5))
        starts.append(min((q for q in leaders[p.k] if q is not p),
                          key=lambda q: q.best, default=p).W)
        if dry:
            starts = starts[:2]
        for j, w in enumerate(starts):
            limit = now()+(train-now())/(len(starts)-j)
            if now() >= limit:
                break
            descend(p, w, [(b, 12 if dry else 1800) for b in (5, 20, 80, 320, 1600)], limit)
            stats["starts"] += 1
            log("deep", k=p.k, j=j, surrogate=p.best)
        if now() < until:
            polish(p, until)
        err = score(p.state(p.W), "best_family", p.report(), p.best)
        log("finalist", "pairs", **p.report(), max_err=err)
        checkpoint("finalist", True)
    return sorted(finalists, key=lambda p: p.best)[:5]


def release(p, index, angle, warm, until):
    label = f"release_{index}_{angle}"
    psi = math.cos(angle)*p.state(p.W)+math.sin(angle)*warm
    x = np.ascontiguousarray(psi).view(float).ravel()
    params = dict(index=index, angle=angle, **p.report())
    eye = np.eye(256)
    for beta in (320, 1280):
        stop = now()+(until-now())/(2 if beta == 320 else 1)
        calls = 0

        def objective(z):
            nonlocal calls
            if now() >= stop:
                raise Stop
            calls += 1
            n = np.linalg.norm(z)
            a = z.view(complex).reshape(P.shape)/n
            terms, values = [], []
            for cut in P.cuts:
                m = P.flatten(a, cut)
                r = 256*(m@m.conj().T)-eye
                values.append(dot(r, r)/256)
                terms.append(P.unflatten(r@m, cut))
            e = np.array(values)
            f, weights = smooth(e, beta)
            g = sum((4*wi)*term for wi, term in zip(weights, terms))
            g = (g-a*dot(a, g))/n
            if e.max() < best.get(label, (np.inf,))[0]**2 or e.max() < threshold**2:
                score(a, label, dict(params, beta=beta, calls=calls))
            checkpoint("release")
            return f, np.ascontiguousarray(g).view(float).ravel()

        try:
            minimize(objective, x, method="L-BFGS-B", jac=True,
                     options=dict(maxiter=10000, maxcor=8, gtol=1e-12, ftol=1e-15))
        except Stop:
            pass
        if label in best:
            x = best[label][1].view(float).ravel().copy()
        log("phase", label=label, beta=beta, calls=calls, max_err=stats.get(label))
    stats["releases"].append(dict(label=label, max_err=stats.get(label)))
    checkpoint("released", True)


def run():
    checkpoint("startup", True)
    pool = census(start+(5 if dry else 350))
    screen(pool, start+(14 if dry else 1540))
    winners = deep(start+(28 if dry else 3650))
    shared = here.parent/"shared_best.npy"
    path = shared if shared.exists() else root/"evo"/"best_state.npy"
    warm = np.load(path, allow_pickle=False).reshape(P.shape)
    warm = warm/np.linalg.norm(warm)
    log("warm", path=str(path), max_err=P.metrics(warm)["max_err"])
    tasks = [(i, p, angle) for angle in (0., .12) for i, p in enumerate(winners)]
    for j, (i, p, angle) in enumerate(tasks):
        if now() >= end:
            break
        release(p, i, angle, warm, now()+(end-now())/(len(tasks)-j))
    checkpoint("finished", True)
    if not dry:
        with (out/"notebook.md").open("a", encoding="utf8") as f:
            print("\n- **Numerical (timed command):**", {k: stats[k] for k in
                  ("samples", "codes", "alignments", "starts", "polished")}, file=f)
            print("- **Verified (engine re-scored, timed command):** family", stats["family"],
                  "releases", stats["releases"], "overall", stats.get("best_state"), file=f)


if __name__ == "__main__":
    run()
