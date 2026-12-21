import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import sys
import time
from collections import Counter

import numpy as np
from scipy.optimize import minimize

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from engine.core import Problem

P = Problem(8, 4)
D = np.arange(65536)
LABEL = np.array([0, 1, 2, 4])
DIGITS = (D[:, None] >> np.arange(14, -1, -2)) & 3
SMOKE = "--smoke" in sys.argv
CMD = "python -B " + str(Path(__file__).resolve().relative_to(ROOT))
LOG = HERE / ("controls.jsonl" if SMOKE else "progress.jsonl")
T0 = time.monotonic()
clock = lambda: time.monotonic() - T0
unit = lambda x: x / np.linalg.norm(x)
record = 2 * math.sqrt(3) - 3
rng = np.random.default_rng(220704)


def log(event, **kw):
    with LOG.open("a", encoding="utf-8") as f:
        print(json.dumps(dict(sec=round(clock(), 2), event=event, **kw)), file=f)


def note(tag, message):
    if not SMOKE:
        with (HERE / "notebook.md").open("a", encoding="utf-8") as f:
            print(f"\n- **{tag}:** {message} Reproduce: `{CMD}`.", file=f)


def score(state):
    global record
    state = unit(state.reshape(P.shape))
    e = P.metrics(state)["max_err"]
    if e < record and not SMOKE:
        with (HERE / "best.tmp").open("wb") as f:
            np.save(f, state)
        os.replace(HERE / "best.tmp", HERE / "best_state.npy")
        record = e
        log("record", max_err=e)
        note("verified (re-scored)", f"Saved candidate with max_err={e:.17g}.")
    return e


def action(g):
    sections = [np.array([[x, -1], [1, 0]]) for x in range(7)] + [np.eye(2, dtype=int)]
    out = np.zeros(len(D), int)
    ph = np.zeros(len(D), np.int16)
    perm = []
    for x, tx in enumerate(sections):
        v = (g @ tx) % 7
        y = 7 if v[1, 0] == 0 else v[0, 0] * pow(int(v[1, 0]), -1, 7) % 7
        perm.append(int(y))
        s = sections[y]
        h = (np.array([[s[1, 1], -s[0, 1]], [-s[1, 0], s[0, 0]]]) @ v) % 7
        a, b = h[0] * pow(int(h[1, 1]), -1, 7) % 7
        assert h[1, 0] == 0 and a in (1, 2, 4)
        r = (LABEL[DIGITS[:, x]] * pow(int(a), -1, 7)) % 7
        ph += (r*b % 7).astype(np.int16)
        out += np.searchsorted(LABEL, r) << (14-2*y)
    return out, ph % 7, perm


class Sector:
    def __init__(self):
        self.gen = [action(np.array(x)) for x in ([[0, -1], [1, 0]], [[1, 1], [0, 1]])]
        for word, order in [([0], 2), ([1], 7), ([0, 1], 3)]:
            v, h = D, np.zeros(len(D), int)
            for k in word * order:
                w, a, _ = self.gen[k]
                h += a[v]
                v = w[v]
            assert np.array_equal(v, D) and not (h % 7).any()
        group = {tuple(range(8))}
        stack = list(group)
        while stack:
            p = stack.pop()
            for _, _, q in self.gen:
                v = tuple(q[i] for i in p)
                if v not in group:
                    group.add(v)
                    stack.append(v)
        assert len(group) == 168
        def canon(side):
            return frozenset(side if 0 in side else set(range(8))-side)
        cuts = [frozenset(s) for s, _ in P.cuts]
        self.orbits = []
        seen = set()
        for side in cuts:
            if side in seen:
                continue
            orbit = {canon({g[i] for i in side}) for g in group}
            self.orbits.append(sorted(cuts.index(s) for s in orbit))
            seen |= orbit
        assert sorted(map(len, self.orbits)) == [7, 7, 21]
        self.reps = [P.cuts[o[0]] for o in self.orbits]
        phase = np.full(len(D), -1)
        self.ids = np.full(len(D), 432, dtype=np.intp)
        self.weights = np.zeros(len(D), complex)
        dim = 0
        for root in D:
            if phase[root] >= 0:
                continue
            phase[root] = 0
            stack, words, valid = [root], [], True
            while stack:
                v = stack.pop()
                words.append(v)
                for w, a, _ in self.gen:
                    dst, b = w[v], (phase[v]+a[v]) % 7
                    if phase[dst] < 0:
                        phase[dst] = b
                        stack.append(dst)
                    else:
                        valid &= phase[dst] == b
            if valid:
                self.ids[words] = dim
                self.weights[words] = np.exp(2j*np.pi*phase[words]/7)/np.sqrt(len(words))
                dim += 1
        assert dim == 432
        self.wc = self.weights.conj()
        self.live_words = int(np.count_nonzero(self.weights))

    def expand(self, z):
        return (self.weights * np.append(z, 0)[self.ids]).reshape(P.shape)

    def adj(self, v):
        w = v.ravel() * self.wc
        return (np.bincount(self.ids, w.real, minlength=433)[:432] +
                1j*np.bincount(self.ids, w.imag, minlength=433)[:432])


def terms(z, sec, grad=True):
    x = unit(z)
    state = sec.expand(x) if sec else x.reshape(P.shape)
    vals, gs = [], []
    for cut in (sec.reps if sec else P.cuts):
        m = P.flatten(state, cut)
        rho = m @ m.conj().T
        purity = np.vdot(rho, rho).real * 256
        vals.append(purity-1)
        if grad:
            t = P.unflatten(rho @ m, cut)
            g = sec.adj(t) if sec else t.ravel()
            gs.append((4/np.linalg.norm(z))*(256*g-purity*x))
    return np.array(vals), np.array(gs)


class Timeout(Exception):
    pass


def smooth(z, sec, beta, steps, deadline):
    best = [np.inf, z.copy()]
    def fun(r):
        if clock() >= deadline:
            raise Timeout
        zz = r.view(complex)
        f, g = terms(zz, sec)
        peak = f.max()
        if peak < best[0]:
            best[:] = peak, unit(zz)
            if peak < record**2 + 1e-13:
                score(sec.expand(zz) if sec else zz)
        q = np.exp(beta*(f-peak))
        return peak+np.log(q.sum())/beta, np.ascontiguousarray((q/q.sum()) @ g).view(float)
    try:
        minimize(fun, np.ascontiguousarray(z).view(float), jac=True, method="L-BFGS-B",
                 options=dict(maxiter=steps, ftol=2e-14, gtol=1e-10, maxcor=7))
    except Timeout:
        pass
    return best[1]


def minimax(z, sec, steps, deadline):
    # Prox-linear model of the exact maximum. Its dual has only three variables.
    tau = .2
    for _ in range(steps):
        if clock() >= deadline:
            break
        f, g = terms(z, sec)
        k = len(f)
        gram = (g.conj() @ g.T).real
        dual = minimize(lambda q: (.5*tau*q@gram@q-q@f, tau*gram@q-f),
                        np.ones(k)/k, jac=True, method="SLSQP",
                        bounds=[(0, 1)]*k, constraints=[dict(type="eq", fun=lambda q:q.sum()-1,
                                                             jac=lambda q:np.ones(k))],
                        options=dict(ftol=1e-13, maxiter=40))
        v = unit(z-tau*(dual.x @ g))
        fv = terms(v, sec, False)[0].max()
        if fv < f.max():
            z, tau = v, min(1., tau*1.35)
            if fv < record**2 + 1e-13:
                score(sec.expand(z))
        else:
            tau *= .4
        if tau < 1e-9:
            break
    return z


def fingerprint(z, sec):
    x = sec.expand(z)
    # Purities by orbit plus quartiles of squared Schmidt coefficients distinguish
    # equal-height endpoints without relying on a global phase convention.
    return [[round(float(v), 6) for v in np.quantile(
        256*np.linalg.svd(P.flatten(x, c), compute_uv=False)**2, [0,.25,.5,.75,1])]
            for c in sec.reps]


def controls(sec):
    z = unit(rng.normal(size=432)+1j*rng.normal(size=432))
    x = sec.expand(z).ravel()
    proj = sec.expand(sec.adj(x)).ravel()
    assert np.linalg.norm(x-proj) < 1e-12
    residual = max(np.linalg.norm(x[w]-x*np.exp(2j*np.pi*a.astype(float)/7))
                   for w, a, _ in sec.gen)
    assert residual < 1e-12
    e = score(x)
    f, g = terms(z, sec)
    assert abs(e**2-f.max()) < 2e-12
    all_f = terms(x, None, False)[0]
    assert all(max(abs(all_f[o]-v)) < 2e-12 for o,v in zip(sec.orbits,f))
    u = unit(rng.normal(size=432)+1j*rng.normal(size=432))
    h = 2e-6
    fd = (terms(z+h*u, sec, False)[0]-terms(z-h*u, sec, False)[0])/(2*h)
    assert np.max(abs(fd-(g.conj()@u).real)) < 1e-7
    log("controls", dim=432, live_words=sec.live_words, group_order=168, cut_orbits=sec.orbits, residual=residual,
        random_state_max_err=e, fd_residual=float(np.max(abs(fd-(g.conj()@u).real))))
    return z


def census(sec, state, limit=None):
    # All frames projected exactly. Collapse global-phase duplicates, then
    # reservoir-sample distinct frames uniformly, separately by conjugation.
    pools, seen = [[], []], [set(), set()]
    n = 0
    for p in itertools.islice(itertools.permutations(range(8)), limit):
        x = state.transpose(p).ravel()
        for j in (0, 1):
            z = sec.adj(x if j == 0 else x.conj())
            if np.linalg.norm(z) < 1e-14:
                continue
            z = unit(z)
            anchor = np.flatnonzero(abs(z) >= .999999999*max(abs(z)))[0]
            z *= np.exp(-1j*np.angle(z[anchor]))
            sig = hashlib.blake2b(np.rint(z.view(float)*1e9).astype('int64'),digest_size=16).digest()
            if sig in seen[j]:
                continue
            seen[j].add(sig)
            slot = len(pools[j]) if len(pools[j]) < 96 else rng.integers(len(seen[j]))
            if slot < 96:
                item = ("frame:"+''.join(map(str,p))+":"+str(j), z)
                if slot == len(pools[j]):
                    pools[j].append(item)
                else:
                    pools[j][slot] = item
        n += 1
        if n % 4096 == 0:
            log("projection_count", frames=n, distinct=list(map(len,seen)))
    log("census", frames=n, projections=2*n, distinct=list(map(len,seen)), kept=list(map(len,pools)))
    note("numerical", f"Projected {n} party frames each for record and conjugate; "
         f"{list(map(len,seen))} distinct nonzero projections at 1e-9 coordinate resolution.")
    return pools[0]+pools[1]


def run():
    sec = Sector()
    z = controls(sec)
    warm = np.load(ROOT/"evo"/"best_state.npy", allow_pickle=False).reshape(P.shape)
    baseline = score(warm)
    assert abs(baseline-(2*math.sqrt(3)-3)) < 1e-9
    pool = census(sec, warm, 2 if SMOKE else None)
    if SMOKE:
        s = smooth(pool[0][1], sec, 10, 35, 44)
        s = smooth(s, sec, 80, 35, 48)
        v = minimax(s, sec, 16, 50)
        t = score(sec.expand(v))
        assert t < score(sec.expand(pool[0][1]))
        release = smooth(unit(sec.expand(v).ravel()+.01*P.random_state(rng).ravel()), None, 50, 1, 165)
        log("smoke_pass", sector_score=t, fingerprint=fingerprint(v,sec),
            release_score=score(release), record_baseline=baseline)
        return
    shared = HERE.parent/"shared_best.npy"
    if shared.is_file():
        s = np.load(shared, allow_pickle=False).reshape(P.shape)
        for j in range(12):
            x = s.transpose(rng.permutation(8))
            c = sec.adj(x if j%2 else x.conj())
            if np.linalg.norm(c)>1e-14:
                pool.append((f"shared:{j}",unit(c)))
    ranked = sorted([(score(sec.expand(v)), name, v) for name,v in pool], key=lambda t:t[0])
    log("screen", n=len(ranked), leading=[(e,n) for e,n,_ in ranked[:10]])
    selected = []
    for e,n,v in ranked:
        if all(abs(np.vdot(v,w)) < .9999 for _,w in selected):
            selected.append((n,v))
    best, low = z, np.inf
    floors, basins = Counter(), Counter()
    i = 0
    while clock() < 2230:
        phase = i%5
        if phase in (0,1,2) and selected:
            name, zz = selected.pop(0 if phase != 2 else int(rng.integers(len(selected))))
        else:
            zz = unit(rng.normal(size=432)+1j*rng.normal(size=432))
            name = "gaussian"
            if phase == 4 and i>0:
                zz, name = unit(best+rng.uniform(.12,.7)*zz), "perturb-sector"
        deep = i%4==0
        deadline = min(clock()+(95 if deep else 39),2230)
        for beta,it in [(7,100 if deep else 40),(55,100 if deep else 40),(500,60 if deep else 25)]:
            zz = smooth(zz, sec, beta, it, deadline-4)
        zz = minimax(zz, sec, 48, deadline)
        e = score(sec.expand(zz))
        fp = fingerprint(zz,sec)
        floors[f"{e:.3f}"] += 1
        basins[json.dumps(np.round(fp,2).tolist())] += 1
        if e < low:
            best, low = zz.copy(), e
            note("verified (re-scored)", f"Trial {i+1}, {name}: new sampled sector floor {low:.15g}.")
        i += 1
        log("sector_endpoint", i=i, source=name, max_err=e, best=low, fingerprint=fp,
            orbit_multiplicities=list(map(len,sec.orbits)), floor_counts=floors,
            different_fingerprints=len(basins))
    note("verified (re-scored)", f"Best sector endpoint {low:.15g} across {i} finite-budget trials; "
         f"rounded score counts {dict(floors)}; fingerprints and start identities in progress.jsonl. Not a lower bound.")
    log("sector_summary", trials=i, best=low, floor_counts=floors, fingerprint_counts=basins)
    # An unperturbed full gradient would stay invariant. Seed transverse
    # directions and retain the best sector endpoint as the release anchor.
    anchor = sec.expand(best).ravel()
    release_low = np.inf
    for eps in itertools.cycle([.025,.12,.3,.06,.18,.4]):
        if clock() >= 2640:
            break
        noise = P.random_state(rng).ravel()
        noise = unit(noise-sec.expand(sec.adj(noise)).ravel())
        v = unit(anchor+eps*noise)
        deadline = min(2640,clock()+88)
        for beta, budget in [(25,.5),(200,1.)]:
            v = smooth(v, None, beta, 160, deadline-(1-budget)*80)
        err = score(v)
        log("release", noise=eps, max_err=err, sector_best=low)
        if err < release_low:
            release_low = err
            note("verified (re-scored)", f"Best sampled full-space release so far: {err:.15g} (noise {eps}).")


if __name__ == "__main__":
    try:
        run()
    except Exception:
        import traceback
        log("exception", trace=traceback.format_exc())
        raise SystemExit(1)
