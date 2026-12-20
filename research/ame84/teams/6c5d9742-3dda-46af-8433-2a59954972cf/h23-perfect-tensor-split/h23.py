import itertools
import json
import os
from pathlib import Path
import sys
import time

import numpy as np
from scipy.optimize import minimize
from scipy.special import logsumexp
from threadpoolctl import threadpool_limits

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from engine.core import Problem

P = Problem(8, 4)
SMOKE = "--smoke" in sys.argv
LOG = HERE / ("smoke.jsonl" if SMOKE else "progress.jsonl")
CMD = "python -B " + str(Path(__file__).resolve().relative_to(HERE.parents[2]))
START = time.monotonic()
BEST = np.inf
RNG = np.random.default_rng(2026122023)
PROTECTED = [i for i, (s, _) in enumerate(P.cuts)
             if all((2*k in s) == (2*k+1 in s) for k in range(4))]


def log(kind, **kw):
    with LOG.open("a", encoding="utf-8") as f:
        print(json.dumps(dict(event=kind, seconds=round(time.monotonic()-START, 2), **kw)), file=f)


def note(text):
    if not SMOKE:
        with (HERE / "notebook.md").open("a", encoding="utf-8") as f:
            print("\n" + text + f" Reproduce: `{CMD}`.", file=f)


def mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a = (a << 1) ^ (19 if a & 8 else 0)
    return r


def trace(u):
    v = u
    for _ in range(3):
        u = mul(u, u)
        v ^= u
    assert v in (0, 1)
    return v


def cycles(perm):
    left = set(range(len(perm)))
    while left:
        orbit = []
        j = min(left)
        while j in left:
            left.remove(j)
            orbit.append(j)
            j = perm[j]
        assert j == orbit[0]
        yield orbit


T = np.array([mul(8, u) for u in range(16)])
orbits = list(cycles(T))
assert sorted(map(len, orbits)) == [1, 5, 5, 5]
zeta = np.exp(2j*np.pi/5)
q2 = (np.indices((4, 4)).sum(axis=0).ravel()+2) % 5
groups = [np.flatnonzero(q2 == k) for k in range(5)]
F = np.zeros((16, 16), complex)
for k, group in enumerate(groups):
    for col, orb in zip(group, [o for o in orbits if not k or len(o) == 5], strict=True):
        F[orb, col] = zeta**(-k*np.arange(len(orb)))/np.sqrt(len(orb))
X, Y = np.indices((16, 16)).reshape(2, -1)
SUP = (X, Y, X ^ Y, X ^ np.array([mul(2, int(y)) for y in Y]))
assert all(len(set(zip(SUP[i], SUP[j]))) == 256 for i, j in itertools.combinations(range(4), 2))
orbids = np.empty(256, int)
sign = []
for j, o in enumerate(cycles(16*T[X]+T[Y])):
    orbids[o] = j
    tr = [trace(mul(mul(mul(int(X[a]), int(X[a])), mul(int(X[a]), int(X[a]))), int(Y[a]))) for a in o]
    assert len(set(tr)) == 1
    sign.append(tr[0])
assert len(sign) == 52

generators = []
for group in groups:
    n = len(group)
    gen = []
    for j in range(n):
        a = np.zeros((n, n), complex)
        a[j, j] = 1j
        gen.append(a)
        for i in range(j):
            for c in [1, 1j]:
                a = np.zeros((n, n), complex)
                a[i, j], a[j, i] = c, -np.conj(c)
                gen.append(a)
    generators.append(np.array(gen))


def act(a, s, k):
    return np.moveaxis((a @ np.moveaxis(s, k, 0).reshape(16, -1)).reshape((16,)*4), 0, k)


def family(x, base):
    seed = np.zeros((16,)*4, complex)
    seed[SUP] = np.exp(1j*x[208:][orbids])/16
    s = seed
    cache = []
    offset = 0
    for k in range(4):
        U = np.zeros((16, 16), complex)
        blocks = []
        for b, (g, gen) in enumerate(zip(groups, generators)):
            h = x[offset:offset+len(gen)] @ gen.reshape(len(gen), -1)
            offset += len(gen)
            L = np.linalg.inv(np.eye(len(g))-h.reshape(len(g), -1))
            B = base[k][b]
            A = (2*L-np.eye(len(g))) @ B
            U[np.ix_(g, g)] = A
            blocks.append((L, A+B))
        A = U @ F.conj().T
        cache.append((s, A, blocks))
        s = act(A, s, k)

    def back(d):
        grad = np.empty(260)
        d = d.reshape((16,)*4)
        offset = 208
        for k in reversed(range(4)):
            prev, A, blocks = cache[k]
            M = (np.moveaxis(d, k, 0).reshape(16, -1) @
                 np.moveaxis(prev, k, 0).reshape(16, -1).conj().T) @ F
            offset -= 52
            p = offset
            for g, gen, (L, R) in zip(groups, generators, blocks):
                G = L.conj().T @ M[np.ix_(g, g)] @ R.conj().T
                grad[p:p+len(gen)] = np.einsum("ij,kij->k", G.conj(), gen).real
                p += len(gen)
            d = act(A.conj().T, d, k)
        grad[208:] = np.bincount(orbids, (d[SUP].conj()*1j*seed[SUP]).real)
        return grad

    return s.reshape(P.shape), back


def initial(j):
    x = np.zeros(260)
    base = []
    for k in range(4):
        row = []
        for g in groups:
            n = len(g)
            if j < 4:
                B = np.eye(n) if j < 2 else np.fft.fft(np.eye(n))/np.sqrt(n)
            else:
                Q, R = np.linalg.qr(RNG.normal(size=(n, n))+1j*RNG.normal(size=(n, n)))
                B = Q * (R.diagonal()/abs(R.diagonal()))
            row.append(B)
        base.append(row)
    x[208:] = np.array(sign)*(j % 2)*np.pi/3 if j < 4 else RNG.uniform(-np.pi, np.pi, 52)
    return x, base


# Within the invariant sector each cut is five disjoint charge blocks.
q4 = (np.indices((4,)*4).sum(axis=0).ravel()+4) % 5
idx = np.arange(65536).reshape(P.shape)
indices = []
for cut in P.cuts:
    flat = P.flatten(idx, cut)
    indices.append([flat[np.ix_(q4 == k, q4 == (-k) % 5)] for k in range(5)])


def loss(s, restricted, combine):
    vals, mats = [], []
    use = [i for i in range(35) if i not in PROTECTED] if restricted else range(35)
    sr = s.ravel()
    for i in use:
        mm = [sr[a] for a in indices[i]] if restricted else [P.flatten(s, P.cuts[i])]
        rs = [m @ m.conj().T for m in mm]
        vals.append(256*sum(np.vdot(r, r).real for r in rs)-1)
        mats.append((mm, rs))
    vals = np.array(vals)
    f, weights = combine(vals)
    grad = np.zeros(65536, complex)
    for i, (mm, rs), w in zip(use, mats, weights):
        if w == 0:
            continue
        for h, (m, r) in enumerate(zip(mm, rs)):
            v = (1024*w)*(r @ m)
            if restricted:
                grad[indices[i][h]] += v
            else:
                grad += P.unflatten(v, P.cuts[i]).ravel()
    return f, grad.reshape(P.shape), vals


def smooth(beta):
    def fn(v):
        t = logsumexp(beta*v)
        return t/beta, np.exp(beta*v-t)
    return fn


def score(s):
    return P.metrics(s)["max_err"]


def record(s, proxy, label):
    global BEST
    if proxy > BEST + 2e-12:
        return
    s = s / np.linalg.norm(s)
    e = score(s)
    if e < BEST:
        BEST = e
        if not SMOKE:
            path = HERE / "best_state.tmp.npy"
            np.save(path, s)
            os.replace(path, HERE / "best_state.npy")
        log("best", label=label, engine=e)


class Deadline(Exception):
    pass


def optimize(x, mapping, restricted, until, label, limit):
    # Epigraph augmented Lagrangian on squared errors: v_i(x) <= tau.
    # Eliminate tau exactly: positive multipliers must sum to one.
    best = [np.inf, x.copy()]
    m = 32 if restricted else 35
    dual = np.ones(m)/m
    start = time.monotonic()
    for stage, frac in enumerate([.19, .40, .59, .79, 1.]):
        deadline = start+frac*(until-start)
        al = stage >= 2
        rho = 12*5**(stage-2)
        best_w = [dual]

        def penalty(v):
            raw = dual+rho*v
            order = np.sort(raw)[::-1]
            shifts = (order.cumsum()-1)/np.arange(1, m+1)
            shift = shifts[np.flatnonzero(order > shifts)[-1]]
            w = np.maximum(0, raw-shift)
            return shift/rho+(w@w-dual@dual)/(2*rho), w

        def fg(y):
            if time.monotonic() > deadline:
                raise Deadline
            st, pull = mapping(y)
            f, g, v = loss(st, restricted, penalty if al else smooth([8, 48][stage]))
            mx = np.sqrt(max(0., v.max()))
            if mx < best[0]:
                best[:] = [mx, y.copy()]
                if al:
                    best_w[0] = penalty(v)[1]
                record(st, mx, label)
            return f, pull(g)

        try:
            r = minimize(fg, x, jac=True, method="L-BFGS-B",
                         options=dict(maxiter=limit, maxls=12, maxcor=6, ftol=2e-13, gtol=1e-8))
            x = r.x
            status = str(r.message)
        except Deadline:
            x = best[1].copy()
            status = "time slice"
        if al:
            x = best[1].copy()
            dual = best_w[0]
        log("stage", label=label, stage=stage, status=status, elapsed=time.monotonic()-start)
    return best[1]


def fingerprint(s):
    s = s / np.linalg.norm(s)
    out = {}
    for a in itertools.combinations(range(8), 3):
        m = s.transpose(a+tuple(k for k in range(8) if k not in a)).reshape(64, -1)
        out["".join(map(str, a))] = float(np.linalg.norm(64*(m@m.conj().T)-np.eye(64))/8)
    return {k:v for k, v in out.items() if v > 1e-6}


def full(y):
    z = np.ascontiguousarray(y).view(np.complex128).reshape(P.shape)
    n = np.linalg.norm(z)
    s = z/n
    def pull(g):
        return np.ascontiguousarray((g-s*np.vdot(s, g).real)/n).ravel().view(float)
    return s, pull


def check():
    x, base = initial(4)
    x[:208] = RNG.normal(0, .08, 208)
    s, back = family(x, base)
    for row in base:
        U = np.zeros((16, 16), complex)
        for g, B in zip(groups, row):
            U[np.ix_(g, g)] = B
        A = U @ F.conj().T
        assert np.allclose(A[:, T], (zeta**q2)[:, None]*A)
        assert np.allclose(A @ A.conj().T, np.eye(16))
    assert abs(np.linalg.norm(s)-1) < 1e-12
    engine = P.cut_errors(s)
    assert engine[PROTECTED].max() < 1e-12
    sv_errors = []
    for cut in P.cuts:
        sv = np.linalg.svd(P.flatten(s, cut), compute_uv=False)
        sv_errors.append(np.linalg.norm(256*sv**2-1)/16)
    assert np.max(abs(engine-sv_errors)) < 1e-11
    fn = smooth(12)
    f, g, v = loss(s, True, fn)
    assert np.allclose(v, np.delete(engine**2, PROTECTED))
    u = RNG.normal(size=260)
    u /= np.linalg.norm(u)
    df = (loss(family(x+1e-5*u, base)[0], True, fn)[0] -
          loss(family(x-1e-5*u, base)[0], True, fn)[0])/2e-5
    discrepancy = abs(back(g) @ u - df)
    assert discrepancy < 1e-7
    log("control", engine=score(s), protected=engine[PROTECTED].tolist(),
        svd_discrepancy=float(np.max(abs(engine-sv_errors))), directional_discrepancy=discrepancy)


def main():
    check()
    endpoints = []
    counts = {}
    observations = {}
    def endpoint(s, phase, j):
        e = score(s)
        record(s, e, f"{phase}-{j}")
        fp = fingerprint(s)
        counts[phase] = counts.get(phase, 0)+1
        observations.setdefault(phase, []).append(e)
        floor = min(observations[phase])
        log("endpoint", phase=phase, start=j, count=counts[phase], engine=e,
            observed_minimum=floor, within_1e_4=sum(a <= floor+1e-4 for a in observations[phase]),
            nonmaximal_triples=fp, fingerprint_tol=1e-6)
        return e

    for j in range(2 if SMOKE else 12):
        x, base = initial(j if not SMOKE else 4+j)
        mapping = lambda v: family(v, base)
        if j < 4 and not SMOKE:
            seed = mapping(x)[0]
            record(seed, score(seed), f"seed-{j}")
            # Some exact Fourier/identity controls can be stationary.
            x[:208] += RNG.normal(0, .035, 208)
        x = optimize(x, mapping, True, time.monotonic()+(2 if SMOKE else 112),
                     f"family-{j}", 1 if SMOKE else 120)
        e = endpoint(mapping(x)[0], "family", j)
        endpoints.append((e, j, x, base))
        note(f"Numerical — restricted start {j}, engine max_err {e:.12g}; "
             f"observed family minimum {min(t[0] for t in endpoints):.12g} over {len(endpoints)} starts. "
             "Fingerprints in progress.jsonl; this is not a lower bound.")
    selected = sorted(endpoints, key=lambda a:a[0])[:1 if SMOKE else 3]
    for _, j, x, base in selected:
        mapping = lambda v: family(v, base)
        x = optimize(x, mapping, True, time.monotonic()+(1 if SMOKE else 155),
                     f"polish-{j}", 1 if SMOKE else 220)
        s = mapping(x)[0]
        e = endpoint(s, "polished", j)
        note(f"Numerical — polished restricted start {j}: {e:.12g}, of {len(endpoints)} screened starts.")
        # A purely symmetric start stays in the charge sector under full gradients.
        s = s + .003*P.random_state(RNG)
        y = np.ascontiguousarray(s).ravel().view(float)
        y = optimize(y, full, False, time.monotonic()+(5 if SMOKE else 273),
                     f"released-{j}", 1 if SMOKE else 190)
        e = endpoint(full(y)[0], "released", j)
        note(f"Numerical — unrestricted release of start {j}: {e:.12g}.")


if __name__ == "__main__":
    with threadpool_limits(limits=4):
        main()
