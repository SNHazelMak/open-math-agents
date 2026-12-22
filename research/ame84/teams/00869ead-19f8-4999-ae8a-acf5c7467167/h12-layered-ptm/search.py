"""H12: layered PTM search. Run from research/ame84 with -B -X faulthandler."""
import faulthandler
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import sys
import time
import traceback
from collections import Counter

clock = time.perf_counter
START = clock()
for var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
            "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[var] = "4"
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SMOKE = "--smoke" in sys.argv
DRY = "--dry" in sys.argv
OUT = HERE / ("smoke" if SMOKE else "dry" if DRY else ".")
OUT.mkdir(exist_ok=True)
FAULTS = (OUT / "faults.log").open("a")
faulthandler.enable(FAULTS)
sys.stderr = FAULTS
sys.path[:0] = [str(ROOT), str(ROOT / "notes" / "cosci" / "0b78dd0f" / "pilot")]

import numpy as np
from scipy.linalg import expm
from scipy.optimize import minimize
import h12_pilot as pilot
from engine.core import Problem

P = Problem(8, 4)
CUTS = list(itertools.combinations(range(8), 4))
INDEX = {c: i for i, c in enumerate(CUTS)}
TARGET = 2 * math.sqrt(3) - 3
END = START + (48 if SMOKE else 60 if DRY else 2515)
BEST = {}
PRIOR = {}
if not (DRY or SMOKE):
    for name in ("best_state", "best_family", "best_release"):
        path = OUT / (name + ".json")
        if path.exists() and (OUT / (name + ".npy")).exists():
            PRIOR[name] = json.loads(path.read_text())["max_err"]
SUMMARY = dict(k2="undecided", samples={}, codes={}, clifford=Counter(),
               family={}, released=None)
TOP = {3: [], 4: []}


def log(event, file="progress", **fields):
    with (OUT / (file + ".jsonl")).open("a", encoding="utf8") as f:
        print(json.dumps(dict(t=round(clock()-START, 3), event=event, **fields)), file=f, flush=True)


def atomic(name, value):
    tmp = OUT / (name + ".tmp")
    with tmp.open("wb") as f:
        if name.endswith(".npy"):
            np.save(f, value, allow_pickle=False)
        else:
            f.write(json.dumps(value, indent=2).encode())
    os.replace(tmp, OUT / name)


def store(name, state, record):
    atomic(name + ".npy", state)
    atomic(name + ".json", record)


class Candidate(Exception):
    pass


def score(psi, kind, params, check=None, force=False):
    psi = np.ascontiguousarray(psi.reshape(P.shape), dtype=np.complex128)
    psi = psi / np.linalg.norm(psi)
    metrics = P.metrics(psi)
    err = metrics["max_err"]
    assert np.isfinite(err)
    below = err < TARGET - 1e-9
    if below:
        psi /= np.linalg.norm(psi)
        metrics = P.metrics(psi)
        err = metrics["max_err"]
    names = [n for n in ("best_state", kind) if err < BEST.get(n, (PRIOR.get(n, np.inf),))[0]]
    if names or below or force or check is not None:
        errors = P.cut_errors(psi)
        record = dict(**metrics, errors=errors.tolist(), params=params,
                      sha256=hashlib.sha256(psi.tobytes()).hexdigest())
        if check is not None:
            delta = float(np.max(abs(errors - check)))
            log("crosscheck", delta=delta, max_err=err, kind=kind)
            assert delta < 1e-12
        for name in names:
            BEST[name] = err, psi, record
            store(name, psi, record)
            log("improvement", name=name, max_err=err, sha256=record["sha256"])
        if force and kind not in names:
            store(kind, psi, record)
        if below:
            store(f"below_incumbent_{err:.17g}", psi, record)
        if err < 1e-10:
            store("ame_candidate", psi, record)
            independent = []
            for c in CUTS:
                m = psi.transpose(c + tuple(i for i in range(8) if i not in c)).reshape(256, 256)
                rho = np.einsum("ij,kj->ik", m, m.conj())
                independent.append(float(np.linalg.norm(256*rho-np.eye(256))/16))
            log("ame_check", errors=independent)
            raise Candidate
    return err


def decide():
    # On an isotropic space, weight parity is linear. Twisting by that
    # character gives the weight enumerator of a coset of the dual.
    C = math.comb
    M = np.array([[sum((-1)**a * 3**(i-a) * C(j, a) * C(8-j, i-a)
                       for a in range(i+1)) for j in range(9)] for i in range(9)], dtype=np.int64)
    A = np.array([[1, 0, 0, 0, 0, i, j, k, 63-i-j-k]
                  for i in range(64) for j in range(64-i) for k in range(64-i-j)], dtype=np.int64)
    B = A @ M.T
    keep = A[((B >= 64*A) & (B % 64 == 0)).all(1)]
    shadow = (keep * (-1)**np.arange(9)) @ M.T
    survivors = int((shadow >= 0).all(1).sum())
    SUMMARY["k2"] = "excluded by integer Delsarte + shadow" if not survivors else "undecided"
    log("k2", total=len(A), dual=len(keep), survivors=survivors, verdict=SUMMARY["k2"])


BITS = np.arange(15, -1, -1)
IDS = np.arange(65536)
WEIGHT = np.array([i.bit_count() for i in range(256)])[(IDS >> 8) | (IDS & 255)]
PARITY = WEIGHT[:256] % 2


def sample(k, rng):
    # Extend the span only with commuting rows whose entire new coset has weight >=5.
    while True:
        span = np.array([0])
        rows = []
        for _ in range(8-k):
            v = rng.integers(1, 65536, 32*len(span))
            for g in rows:
                v = v[PARITY[((v >> 8) & g) ^ ((g >> 8) & v)] == 0]
            extensions = v[:, None] ^ span
            ok = np.flatnonzero((WEIGHT[extensions] >= 5).all(1))
            if not len(ok):
                break
            rows.append(v[ok[0]])
            span = np.r_[span, extensions[ok[0]]]
        else:
            return (np.array(rows)[:, None] >> BITS) & 1, np.bincount(WEIGHT[span], minlength=9).tolist()


def hexc(S):
    return [f"{v:04x}" for v in S @ (1 << BITS)]


class Code:
    def __init__(self, S):
        self.S = S
        self.x, self.z = pilot.logicals(S)
        self.k = len(self.x)
        self.A = np.array([pilot.cut_classes(S, self.x, self.z, c) for c in CUTS])
        assert self.A.shape == (70, (1 << self.k)-1)
        self.E = None

    def signature(self):
        mask = np.zeros((70, 4**self.k), dtype=np.int16)
        mask[np.arange(70)[:, None], self.A] = 1
        intersections = mask @ mask.T
        dims = np.log2(intersections + 1).astype(int)
        return tuple(sorted(tuple(sorted(row)) for row in dims))

    def encoder(self):
        if self.E is None:
            self.E = pilot.encoder(self.S, self.x, self.z)
        return self.E


def census(stop):
    rng = np.random.default_rng(12)
    pool = {3: [], 4: []}
    seen = {3: set(), 4: set()}
    for i in range(3 if SMOKE else 400):
        for k in pool:
            S, enumerator = sample(k, rng)
            code = Code(S)
            key = tuple(enumerator), code.signature()
            fresh = key not in seen[k]
            if fresh:
                seen[k].add(key)
                pool[k].append(code)
            log("sample", "census", k=k, i=i, generators=hexc(S), enumerator=enumerator, unique=fresh)
            SUMMARY["samples"][k] = i+1
            SUMMARY["codes"][k] = len(pool[k])
        if i % 50 == 0:
            log("census", samples=i+1, unique=SUMMARY["codes"])
        if clock() >= stop:
            break
    log("census_done", samples=SUMMARY["samples"], unique=SUMMARY["codes"])
    return pool


class Pair:
    def __init__(self, u, v, pi):
        self.u, self.v, self.pi = u, v, pi
        self.k = k = u.k
        self.K = K = 1 << k
        self.a = u.A[:35]
        self.b = v.A[[INDEX[tuple(sorted(pi[list(c)]))] for c in pilot.CUTS]]
        ids, inverse = np.unique((self.a[:, :, None]*K**2 + self.b[:, None, :]).ravel(),
                                 return_inverse=True)
        self.cells = inverse.reshape(35, -1)
        self.ca, b = divmod(ids, K*K)
        bs, self.cb = np.unique(b, return_inverse=True)
        j = np.arange(K)
        self.bj = j ^ (bs[:, None] >> k)
        self.bp = (1j**WEIGHT[(bs >> k) & bs & (K-1)])[:, None] * (1-2*PARITY[self.bj & bs[:, None]])
        self.aj = j ^ (self.ca[:, None] >> k)
        self.ap = (1j**WEIGHT[(self.ca >> k) & self.ca & (K-1)])[:, None] * (1-2*PARITY[j & self.ca[:, None]])
        self.lookup = (self.cb[:, None]*K + j)*K + self.aj
        self.size = len(bs)*K*K
        self.params = dict(k=k, U=hexc(u.S), V=hexc(v.S), pi=pi.tolist())
        self.best = np.inf

    def state(self, W):
        ev = self.v.encoder().reshape((2,)*8 + (self.K,)).transpose((*self.pi, 8)).reshape(256, self.K)
        matrix = self.u.encoder() @ (ev @ W).T / math.sqrt(self.K)
        return matrix.reshape((2,)*16).transpose(*[x for i in range(8) for x in (i, i+8)]).reshape(P.shape)

    def evaluate(self, W):
        BW = self.bp[:, :, None] * W[self.bj]
        M = W.conj().T @ BW
        T = np.einsum("ij,ij->i", self.ap, M.ravel()[self.lookup]).real / self.K
        return (T*T)[self.cells].sum(axis=1), T, BW

    def grad(self, W, weights, T, BW):
        g = T * np.bincount(self.cells.ravel(), np.repeat(weights, self.cells.shape[1]), minlength=len(T))
        values = (g[:, None]*self.ap.conj()).ravel()
        idx = self.lookup.ravel()
        N = (np.bincount(idx, values.real, minlength=self.size) +
             1j*np.bincount(idx, values.imag, minlength=self.size)).reshape(BW.shape)
        G = (4/self.K)*(BW @ N).sum(axis=0)
        H = W.conj().T @ G
        return (H-H.conj().T)/2

    def report(self):
        e, T, _ = self.evaluate(self.W)
        return dict(**self.params, formula=self.best, active=np.flatnonzero(e.max()-e < 1e-4).tolist(),
                    nonzero=int(np.count_nonzero(abs(T) > .05)), cells=len(T),
                    W_real=self.W.real.tolist(), W_imag=self.W.imag.tolist())

    def consider(self, W, value):
        if value >= self.best:
            return
        self.best, self.W = value, W.copy()
        if value < SUMMARY["family"].get(self.k, np.inf) or value < TARGET-1e-9:
            actual = score(self.state(W), "best_family", self.report(), np.sqrt(self.evaluate(W)[0]))
            SUMMARY["family"][self.k] = min(actual, SUMMARY["family"].get(self.k, np.inf))


def haar(K, rng):
    Q, R = np.linalg.qr(rng.standard_normal((K, K)) + 1j*rng.standard_normal((K, K)))
    return Q * (np.diag(R) / abs(np.diag(R)))


def perturb(W, eps, rng):
    H = rng.standard_normal(W.shape) + 1j*rng.standard_normal(W.shape)
    return W @ expm(1j*eps*(H+H.conj().T)/math.sqrt(2*len(W)))


class Circuits:
    def __init__(self, k, rng, n=2000):
        self.k = k
        self.gates = []
        self.W = {}
        labels = np.arange(4**k, dtype=np.uint16)
        mapping = np.broadcast_to(labels, (n, len(labels))).copy()
        for _ in range(4*k*k):
            typ = rng.integers(3, size=n)
            i = rng.integers(k, size=n)
            j = (i+1+rng.integers(k-1, size=n)) % k
            self.gates.append((typ, i, j))
            for t in range(3):
                rows = np.flatnonzero(typ == t)
                p, q = i[rows, None].astype(np.uint16), j[rows, None].astype(np.uint16)
                m = mapping[rows]
                x = (m >> (k+p)) & 1
                if t == 0:
                    m ^= ((x ^ ((m >> p) & 1)) << p) * (1 + (1 << k))
                elif t == 1:
                    m ^= x << p
                else:
                    m ^= (x << (k+q)) ^ (((m >> q) & 1) << p)
                mapping[rows] = m
        self.maps = mapping

    def unitary(self, index):
        if index not in self.W:
            W = np.eye(1 << self.k, dtype=complex)
            r = np.arange(len(W))
            for typ, i, j in self.gates:
                p, q = i[index], j[index]
                sel = ((r >> p) & 1)
                if typ[index] == 0:
                    W = ((1-2*sel[:, None])*W + W[r ^ (1 << p)]) / math.sqrt(2)
                elif typ[index] == 1:
                    W *= 1j**sel[:, None]
                else:
                    W = W[r ^ (sel << q)]
            self.W[index] = W
        return self.W[index]

    def screen(self, pair):
        hit = np.zeros((35, self.maps.shape[1]), dtype=np.uint8)
        hit[np.arange(35)[:, None], pair.b] = 1
        counts = hit[np.arange(35)[:, None], self.maps[:, pair.a]].sum(axis=2, dtype=np.uint8)
        worst = counts.max(axis=1)
        idx = int(np.argmin(1000*worst.astype(int) + counts.sum(axis=1).astype(int)))
        W = self.unitary(idx)
        if worst[idx] == 0:
            score(pair.state(W), "clifford_zero", pair.params, np.sqrt(counts[idx]))
            raise AssertionError("unexpected zero Clifford count")
        return int(worst[idx]), idx, W


def smooth(e, beta):
    w = np.exp(beta*(e-e.max()))
    return e.max()+np.log(w.sum())/beta, w/w.sum()


def descend(pair, W, stages, stop):
    eta = .5
    e, T, BW = pair.evaluate(W)
    best, saved = e.max(), W
    for h, (beta, steps) in enumerate(stages):
        stage_end = clock() + (stop-clock())/(len(stages)-h)
        for _ in range(steps):
            if clock() >= stage_end:
                break
            f, weights = smooth(e, beta)
            om = pair.grad(W, weights, T, BW)
            norm = np.vdot(om, om).real
            if norm < 1e-20:
                break
            while eta > 1e-10:
                u, _, vh = np.linalg.svd(W - eta*(W @ om))
                trial = u @ vh
                data = pair.evaluate(trial)
                if smooth(data[0], beta)[0] <= f-1e-4*eta*norm:
                    break
                eta *= .5
            else:
                eta = .05
                break
            e, T, BW = data
            W = trial
            eta = min(.5, eta*1.35)
            if e.max() < best:
                best, saved = e.max(), W
                if best < (TARGET-1e-9)**2:
                    pair.consider(saved, math.sqrt(best))
    pair.consider(saved, math.sqrt(best))
    return math.sqrt(best)


def controls():
    rng = np.random.default_rng(1200)
    stop = min(END, clock()+240)
    for k in (3, 3, 3, 4):
        if clock() >= stop:
            if stop < END:
                raise TimeUp("controls exceeded stage budget")
            return
        pair = Pair(Code(sample(k, rng)[0]), Code(sample(k, rng)[0]), rng.permutation(8))
        W = haar(pair.K, rng)
        e, T, BW = pair.evaluate(W)
        score(pair.state(W), "control", pair.params, np.sqrt(e))
        _, weights = smooth(e, 5)
        G = pair.grad(W, weights, T, BW)
        D = haar(pair.K, rng)
        D = D-D.conj().T
        def cost(t):
            return smooth(pair.evaluate(W @ expm(t*D))[0], 5)[0]
        diff = abs((cost(1e-6)-cost(-1e-6))/2e-6 - np.vdot(G, D).real)
        assert diff < 1e-7, diff
        t = clock()
        for _ in range(20):
            pair.evaluate(W)
        log("speed", k=k, ms=(clock()-t)*50, grad_delta=float(diff))
        circuits = Circuits(k, rng, 1)
        U = circuits.unitary(0)
        L = pilot.logical_paulis(k)
        image = U @ L @ U.conj().T
        M = np.argmax(abs(image.reshape(len(L), -1) @ L.reshape(len(L), -1).conj().T), axis=1)
        assert np.array_equal(M, circuits.maps[0])
        counts = np.array([np.isin(M[a], b).sum() for a, b in zip(pair.a, pair.b)])
        assert np.max(abs(pair.evaluate(U)[0]-counts)) < 1e-12
        score(pair.state(U), "clifford_control", pair.params, np.sqrt(counts))
        assert np.max(abs(P.cut_errors(pair.state(U))**2 - counts)) < 1e-12
    log("controls_done")


def screening(pool, stop):
    rng = np.random.default_rng(12)
    for k, capacity in ((3, 15), (4, 5)):
        until = clock() + (stop-clock())*(.42 if k == 3 else 1)
        circuits = Circuits(k, rng)
        pairs = list(itertools.combinations_with_replacement(pool[k], 2))
        rng.shuffle(pairs)
        elapsed = []
        for group, (u, v) in enumerate(pairs):
            if elapsed and clock()+1.2*np.median(elapsed[-5:]) >= until:
                break
            start = clock()
            for index in range(2 if SMOKE else 30):
                if clock() >= until:
                    break
                pair = Pair(u, v, rng.permutation(8))
                count, circuit, pair.base = circuits.screen(pair)
                SUMMARY["clifford"][count] += 1
                value = descend(pair, perturb(pair.base, .1, rng), [(5, 60)], until)
                log("pair", "pairs", group=group, index=index, circuit=circuit, count=count,
                    short=value, **pair.params)
                TOP[k].append(pair)
                TOP[k].sort(key=lambda p: p.best)
                del TOP[k][capacity:]
            elapsed.append(clock()-start)
            if group % 5 == 0:
                log("screen", k=k, group=group, available=len(pairs), best=SUMMARY["family"])
            if clock() >= until:
                break
        log("screen_done", k=k, retained=len(TOP[k]), counts=SUMMARY["clifford"])


def deep(stop):
    rng = np.random.default_rng(1212)
    pairs = TOP[3] + TOP[4]
    budget = sum(1 if p.k == 3 else 4 for p in pairs)
    for p in pairs:
        units = 1 if p.k == 3 else 4
        until = clock() + (stop-clock())*units/budget
        budget -= units
        starts = [perturb(p.base, eps, rng) for eps in (.05, .2, .5)]
        starts += [haar(p.K, rng) for _ in range(3)]
        other = [q for q in TOP[p.k] if q is not p]
        if other:
            starts.append(min(other, key=lambda q: q.best).W)
        starts.append(p.W)
        for j, W in enumerate(starts):
            if clock() >= until:
                break
            end = clock() + (until-clock())/(len(starts)-j)
            stages = [(b, 3 if SMOKE else 500 if DRY else 3500) for b in (5, 20, 80, 320, 2000)]
            val = descend(p, W, stages, end)
            log("deep_start", k=p.k, start=j, last=val, best=p.best)
        log("deep_pair", "pairs", **p.report())


class TimeUp(Exception):
    pass


def release(p, index, until):
    label = f"release_{index}"
    params = p.report()
    psi = p.state(p.W)
    score(psi, f"family_{index}", params, np.sqrt(p.evaluate(p.W)[0]))
    x = np.ascontiguousarray(psi).view(float).ravel()
    eye = np.eye(256)
    for beta in (320, 1280):
        stop = min(until, clock()+min(90, (until-clock())/(2 if beta == 320 else 1)))
        calls = 0
        def objective(z):
            nonlocal calls
            if clock() >= stop:
                raise TimeUp
            calls += 1
            n = np.linalg.norm(z)
            a = z.view(complex).reshape(P.shape)/n
            errors = []
            terms = []
            for cut in P.cuts:
                m = P.flatten(a, cut)
                residual = 256*(m @ m.conj().T)-eye
                errors.append(np.vdot(residual, residual).real/256)
                terms.append(P.unflatten(residual @ m, cut))
            e = np.array(errors)
            f, w = smooth(e, beta)
            grad = sum((4*wi)*term for wi, term in zip(w, terms))
            grad = (grad-a*np.vdot(a, grad).real)/n
            if e.max() < BEST.get(label, (np.inf,))[0]**2 or e.max() < (TARGET-1e-9)**2:
                actual = score(a, label, dict(params, beta=beta, calls=calls, release=index))
                SUMMARY["released"] = min(actual, SUMMARY["released"] if SUMMARY["released"] is not None else np.inf)
                if actual < BEST.get("best_release", (PRIOR.get("best_release", np.inf),))[0]:
                    BEST["best_release"] = BEST[label]
                    store("best_release", *BEST[label][1:])
            return f, np.ascontiguousarray(grad).view(float).ravel()
        try:
            minimize(objective, x, method="L-BFGS-B", jac=True,
                     options=dict(maxiter=10000, maxcor=8, gtol=1e-12, ftol=1e-15))
        except TimeUp:
            pass
        if label in BEST:
            x = BEST[label][1].view(float).ravel()
        log("release", index=index, beta=beta, calls=calls, best=SUMMARY["released"])


def run():
    log("startup")
    controls()
    if clock() >= END:
        return
    decide()
    pool = census(min(END, clock() + (8 if SMOKE else 480)))
    if clock() >= END:
        return
    screening(pool, min(END, clock() + (8 if SMOKE else 480)))
    if clock() >= END:
        return
    deep(min(END, clock() + (6 if SMOKE else 1020)))
    winners = sorted(TOP[3]+TOP[4], key=lambda p: p.best)[:3]
    release_end = min(END, clock()+299)
    for i, p in enumerate(winners):
        if clock() >= release_end:
            break
        release(p, i, min(clock()+(4 if SMOKE else 180), clock()+(release_end-clock())/(len(winners)-i)))


def finish():
    if "best_state" in BEST:
        store("best_state", *BEST["best_state"][1:])
        SUMMARY["best"] = BEST["best_state"][0]
    elif "best_state" in PRIOR:
        SUMMARY["best"] = PRIOR["best_state"]
    SUMMARY["top"] = [p.report() for p in TOP[3]+TOP[4]]
    family = min(SUMMARY["family"].values(), default=None)
    if family is not None:
        SUMMARY["conclusion"] = [
            f"Finite pilot: best layered error {family:.12g}; below 0.73: {family < .73}.",
            f"Layered gap to incumbent {family-TARGET:+.12g}; not an exclusion."]
    atomic("summary.json", SUMMARY)
    log("finish", **{k: v for k, v in SUMMARY.items() if k != "top"})
    if not (SMOKE or DRY):
        with (OUT / "notebook.md").open("a", encoding="utf8") as notebook:
            print("\n### Timed run (reproduce with the timed command above)", file=notebook)
            print("- **Numerical:** sampled", SUMMARY["samples"], "retained", SUMMARY["codes"],
                  "Clifford best-count histogram", dict(SUMMARY["clifford"]), file=notebook)
            print("- **Verified (engine re-scored):** per-k best", SUMMARY["family"],
                  "best release", SUMMARY["released"], "overall", SUMMARY.get("best"),
                  "(missing values mean not reached).", file=notebook)
            print("- **Numerical:**", *SUMMARY.get("conclusion", ["Incomplete pilot."]), file=notebook)


if __name__ == "__main__":
    if "--decide" in sys.argv:
        decide()
    else:
        log("begin", mode="smoke" if SMOKE else "dry" if DRY else "timed")
        try:
            for attempt in range(3):
                try:
                    run()
                    break
                except Candidate:
                    log("candidate_stop")
                    break
                except Exception:
                    log("abnormal_exit", attempt=attempt, error=traceback.format_exc())
                    if SMOKE or DRY or attempt == 2 or clock() >= END:
                        raise
                    TOP = {3: [], 4: []}
        finally:
            finish()
