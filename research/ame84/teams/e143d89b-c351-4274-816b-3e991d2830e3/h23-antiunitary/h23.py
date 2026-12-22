import os
import time

start = time.monotonic()
for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[key] = "4"
import sys
import json
import itertools
import traceback
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[2]))
dry = "--dry" in sys.argv
prefix = "dry_" if dry else ""
clock = lambda: time.monotonic() - start
report = {"best": None, "sector": None, "status": "imports"}
last = 0


def log(event, **data):
    with (here / (prefix + "progress.jsonl")).open("a", encoding="utf8") as out:
        print(json.dumps(dict(t=round(clock(), 3), event=event, **data)), file=out)


def checkpoint():
    global last
    last = clock()
    report["elapsed"] = last
    path = here / (prefix + "summary.json")
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(report, indent=2), encoding="utf8")
    os.replace(tmp, path)


log("start")
checkpoint()
import warnings
warnings.showwarning = lambda message, *args, **kw: log("warning", text=str(message))
import numpy as np
from scipy.sparse import csr_matrix
from scipy.optimize import minimize
from engine.core import Problem

P = Problem(8, 4)
N = 4**7
z = np.exp(2j*np.pi/7)
charges = np.array([0, 1, 2, 4])
positions = np.arange(7)
digits = np.indices((4,)*7).reshape(7, -1)
powers = 4**(6-positions)
w = np.array([0, 2, 3, 1])
T = powers[(positions+1)%7] @ digits
M = powers[2*positions%7] @ w[digits]
R = powers[-positions%7] @ digits
eye = np.eye(256)
threshold = 2*np.sqrt(3)-3-1e-9
end = 60 if dry else 5395


class Stop(Exception):
    pass


def tick():
    if clock()-last >= 110:
        checkpoint()
        log("checkpoint", **report)
    if clock() >= until:
        raise Stop


def save(name, state):
    path = here / (prefix + name + ".npy")
    tmp = path.with_suffix(".tmp")
    with tmp.open("wb") as f:
        np.save(f, state)
    os.replace(tmp, path)


def score(state, label, sector=False):
    state = state.reshape(P.shape) / np.linalg.norm(state)
    e = P.metrics(state)["max_err"]
    assert np.isfinite(e)
    if sector and (report["sector"] is None or e < report["sector"]):
        report["sector"] = e
        save("sector_best", state)
    if report["best"] is None or e < report["best"]:
        save("best_state", state)
        report.update(best=e, source=label)
        log("best", label=label, error=e)
        checkpoint()
        if e < threshold:
            save("below_incumbent_" + str(time.time_ns()), state)
        if e < 1e-10:
            checks = []
            for cut in itertools.combinations(range(8), 4):
                labels = [i+8 if i in cut else i for i in range(8)]
                rho = np.einsum(state, list(range(8)), state.conj(), labels,
                                list(cut)+[i+8 for i in cut], optimize=True)
                checks.append(float(np.linalg.norm(256*rho.reshape(256, 256)-eye)/16))
            log("independent", errors=checks)
            if max(checks) < 1e-10:
                save("ame_candidate", state)
                report["candidate"] = True
                raise Stop
    return e


def basis(charge):
    # Translation orbits (and multiplier on the zero slice), paired by RK.
    seen = np.zeros(N, bool)
    rows, cols, vals = [], [], []
    dim = 0
    for i in range(N):
        if seen[i]:
            continue
        orbit = {}
        j = i
        for a in range(1 if charge else 3):
            for b in range(7):
                orbit[j] = z**(b*charge)
                j = T[j]
            j = M[j]
        u = np.array(list(orbit))
        v = np.array(list(orbit.values()))
        seen[u] = seen[R[u]] = True
        if charge and len(u) == 1:
            continue
        if R[i] in orbit:
            v *= np.exp(-0.5j*np.angle(orbit[R[i]]))
            parts = [v]
        else:
            u = np.r_[u, R[u]]
            parts = [np.r_[v, v.conj()], np.r_[1j*v, -1j*v.conj()]]
        for part in parts:
            rows.extend(u)
            cols.extend([dim]*len(u))
            vals.extend(part/np.sqrt(len(u)))
            dim += 1
    return csr_matrix((vals, (rows, cols)), shape=(N, dim))


def unit(x):
    return x / np.linalg.norm(x)


def normalize(x):
    return np.r_[unit(x[:d]), unit(x[d:])]


def expand(x):
    a, b = B0 @ x[:d], B1 @ x[d:]
    return (np.stack([a, b, b[M], b[M[M]]])/2).reshape(P.shape)


def pull(g):
    a, b, c, f = g.reshape(4, N)
    return np.r_[(A0 @ a).real, (A1 @ (b+c[M[M]]+f[M])).real]/2


def cuts():
    seen = set()
    result = []
    for triple, size in [((0, 1, 3), 14), ((0, 1, 6), 21)]:
        orbit = {tuple(sorted((a*t+b)%7 for t in triple)) for a in range(1, 7) for b in range(7)}
        assert len(orbit) == size and not seen & orbit
        seen.update(orbit)
        result.append(next(c for c in P.cuts if c[0] == [0]+[j+1 for j in triple]))
    assert seen == set(itertools.combinations(range(7), 3))
    return result


def objective(x, beta, full=False):
    tick()
    y = unit(x) if full else normalize(x)
    s = y.view(complex).reshape(P.shape) if full else expand(y)
    data, losses = [], []
    for cut in P.cuts if full else reps:
        m = P.flatten(s, cut)
        h = 256*(m @ m.conj().T)-eye
        losses.append(np.vdot(h, h).real/256)
        data.append((cut, h, m))
    losses = np.array(losses)
    if report["best"] is not None and losses.max() < report["best"]**2:
        score(s, "release_trial" if full else "sector_trial", not full)
    if beta is not None:
        weights = np.exp(beta*(losses-losses.max()))
        value = losses.max()+np.log(weights.sum())/beta
        weights /= weights.sum()
        grad = np.zeros_like(s)
    jac = []
    for i, (cut, h, m) in enumerate(data):
        g = P.unflatten(4*(h @ m), cut)
        if beta is None:
            jac.append(pull(g))
        else:
            grad += weights[i]*g
    if full:
        g = grad.ravel().view(float)
        return value, (g-y*(g@y))/np.linalg.norm(x)
    jac = np.stack(jac) if beta is None else pull(grad)[None, :]
    for k in (slice(None, d), slice(d, None)):
        jac[:, k] -= (jac[:, k] @ y[k])[:, None]*y[k]
        jac[:, k] /= np.linalg.norm(x[k])
    return (losses, jac) if beta is None else (value, jac[0])


def polish(x, trail):
    # SLSQP's dense QP is restricted to the recent descent and active gradients.
    for _ in range(1 if dry else 5):
        losses, jac = objective(x, None)
        directions = np.vstack([jac, np.asarray(trail[-12:])-x])
        _, sv, q = np.linalg.svd(directions, full_matrices=False)
        q = q[sv > 1e-12]
        cache = {}

        def constraints(v):
            if not np.array_equal(cache.get("v"), v):
                l, j = objective(x+v[:-1]@q, None)
                cache.update(v=v.copy(), val=v[-1]-l, jac=np.c_[-j@q.T, np.ones(2)])
            return cache["val"]

        def deriv(v):
            constraints(v)
            return cache["jac"]

        v0 = np.r_[np.zeros(len(q)), losses.max()]
        res = minimize(lambda v: (v[-1], np.eye(len(v))[-1]), v0, jac=True, method="SLSQP",
                       constraints={"type": "ineq", "fun": constraints, "jac": deriv},
                       options={"maxiter": 8 if dry else 24, "ftol": 1e-13})
        y = normalize(x+res.x[:-1]@q)
        if objective(y, None)[0].max() >= losses.max():
            break
        trail.append(x)
        x = y
    return x


def seeds():
    mul = np.array([np.zeros(4, int), np.arange(4), w, w[w]])
    trace = np.array([1, 1, -1, -1])
    graph = np.ones(N)/128
    for i in range(7):
        for j in range(1, 4):
            graph *= trace[mul[j, mul[digits[i], digits[(i+j)%7]]]]
    assert np.array_equal(graph, graph[M]) and np.array_equal(graph, graph[R])
    g0 = (A0 @ graph).real
    chars = trace[mul[np.arange(1, 4)[:, None], digits[:, None, :]]]
    for count in (1, 2, 3):
        for sites in itertools.combinations(range(1, 7), count-1):
            for labels in itertools.product(range(3), repeat=count):
                tick()
                a = graph.copy()
                for p, l in zip((0,)+sites, labels):
                    a *= chars[p, l]
                b = (A1 @ a).real
                if np.linalg.norm(b) < 1e-10:
                    continue
                v = (A0 @ a).real
                mix = (0.35, -0.8, 1.4)[sum(labels+sites)%3]
                yield normalize(np.r_[g0 if count == 1 else g0+mix*unit(v), b])


def controls(x):
    s = expand(x)
    a = s.reshape(4, N)
    diffs = [np.max(abs(a[:, T]-z**charges[:, None]*a)),
             np.max(abs(a[[0, 3, 1, 2]][:, M]-a)),
             np.max(abs(a[:, R]-a.conj())),
             np.max(abs(a @ a.conj().T-np.eye(4)/4))]
    assert max(diffs) < 1e-12, diffs
    v = unit(np.cos(np.arange(len(x))*1.1))
    f, g = objective(x, 20)
    fd = (objective(x+1e-5*v, 20)[0]-objective(x-1e-5*v, 20)[0])/2e-5
    assert abs(fd-g@v) < 1e-7
    e = score(s, "control", True)
    assert abs(e-np.sqrt(max(objective(x, None)[0]))) < 1e-12
    report.update(residuals=list(map(float, diffs)), gradient_error=float(abs(fd-g@v)),
                  dims=[d, B1.shape[1]], orbits=[14, 21])
    log("controls", **report)


def run():
    global until, B0, B1, A0, A1, d, reps
    until = end
    log("imported")
    B0, B1 = basis(0), basis(1)
    A0, A1 = B0.getH().tocsr(), B1.getH().tocsr()
    d = B0.shape[1]
    assert d+B1.shape[1] == 3132
    reps = cuts()
    t0 = clock()
    available = end-t0
    report["status"] = "screen"
    tick()
    controls(normalize(np.sin(np.arange(3132)*1.237+1)))
    pool = []
    for i, x in enumerate(seeds()):
        s = expand(x)
        if i == 0:
            log("graph", error=score(s, "graph", True))
        cross = 0
        for c in reps:
            m = P.flatten(s, c)
            cross += np.linalg.norm(m[:64]@m[64:].conj().T)**2
        pool.append((float(cross), i, x))
        if clock() > t0+available*0.08 or (dry and i >= 15):
            break
    log("screen", count=len(pool))
    pool.sort(key=lambda item: item[0])
    if not dry:
        # Keep the graph control and representatives of both character weights.
        first = [min((p for p in pool if lo <= p[1] < hi), key=lambda p: p[0], default=None)
                 for lo, hi in ((0, 1), (3, 57), (57, 462))]
        pool = [p for p in first if p is not None]+pool
    unique = []
    for _, i, x in pool:
        if all(abs(x@y) < 1.999999 for _, y in unique):
            unique.append((i, x))
        if len(unique) == 96:
            break
    endpoints = []
    report["status"] = "sector"
    until = t0+available*0.69
    try:
        for i, x in unique:
            trail = [x]
            for beta, n in [(4, 320), (40, 190), (320, 140), (1280, 90), (5000, 65)]:
                def step(y):
                    trail.append(normalize(y))
                    if len(trail) > 13:
                        trail.pop(0)
                result = minimize(objective, x, args=(beta,), jac=True, method="L-BFGS-B",
                                  callback=step, options={"maxiter": 3 if dry else n,
                                                         "ftol": 1e-14, "gtol": 1e-10})
                x = normalize(result.x)
                e = score(expand(x), f"sector_{i}_{beta}", True)
                log("sector", index=i, beta=beta, error=e, iterations=result.nit)
                if beta == 4:
                    endpoints.append((e, i, x))
                elif e < endpoints[-1][0]:
                    endpoints[-1] = (e, i, x)
            x = polish(x, trail)
            e = score(expand(x), f"slsqp_{i}", True)
            log("slsqp", index=i, error=e)
            if e < endpoints[-1][0]:
                endpoints[-1] = (e, i, x)
    except Stop:
        if report.get("candidate"):
            raise
    until = end
    report["status"] = "release"
    checkpoint()
    warm = unit(np.load(Path("evo")/"best_state.npy").reshape(P.shape))
    endpoints.sort(key=lambda item: item[0])
    for angle in (0.12, 0.35, 0.7):
        for rank, (_, i, x) in enumerate(endpoints[:8]):
            until = end if dry or angle != 0.12 else min(end, clock()+available*0.31/min(4, len(endpoints)))
            s = expand(x)
            direction = unit(warm-s*np.vdot(s, warm))
            y = (np.cos(angle)*s+np.sin(angle)*direction).ravel().view(float)
            stage_start, cutoff = clock(), until
            for beta, n, fraction in [(16, 230, .50), (320, 120, .75), (1280, 85, .91), (5000, 60, 1)]:
                until = cutoff if dry else stage_start+(cutoff-stage_start)*fraction
                accepted = [y]
                try:
                    result = minimize(objective, y, args=(beta, True), jac=True, method="L-BFGS-B",
                                      callback=lambda v: accepted.__setitem__(0, v.copy()),
                                      options={"maxiter": 3 if dry else n, "maxcor": 7, "ftol": 1e-14,
                                               "gtol": 1e-10})
                    y = unit(result.x)
                    nit = result.nit
                except Stop:
                    if report.get("candidate") or clock() >= end:
                        raise
                    y = unit(accepted[0])
                    nit = None
                e = score(y.view(complex), f"release_{i}_{angle}_{beta}")
                log("release", index=i, rank=rank, angle=angle, beta=beta, error=e, iterations=nit)


try:
    run()
    report["status"] = "complete"
except Stop:
    report["status"] = "candidate" if report.get("candidate") else "deadline"
except Exception:
    report["status"] = "failed"
    log("exception", text=traceback.format_exc())
    sys.exit(1)
finally:
    checkpoint()
    log("finish", **report)
