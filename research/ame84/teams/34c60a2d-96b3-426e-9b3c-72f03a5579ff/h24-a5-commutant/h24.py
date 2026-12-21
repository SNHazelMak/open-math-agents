"""H24: multi-start minimax search on the protected collective-A5 manifold."""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys
import time
from collections import Counter

import numpy as np
from scipy.special import logsumexp
from threadpoolctl import threadpool_limits

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from engine.core import Problem

P = Problem(8, 4)
D = P.D
SHAPE = P.shape
EYE = np.eye(D)
THRESHOLD = 2 * math.sqrt(3) - 3
REPS = (1, 3, 3, 4, 5)
MULT = (5, 13, 13, 17, 21)


def norm(x):
    return float(np.linalg.norm(x.ravel()))


def unit(x):
    return x / norm(x)


def polar(x):
    u, _, vh = np.linalg.svd(x, full_matrices=False)
    return u @ vh


def kron4(r):
    p = np.kron(r, r)
    return np.kron(p, p)


def normal(rng, shape):
    return rng.normal(size=shape) + 1j * rng.normal(size=shape)


class A5:
    def __init__(self):
        perms = [
            p for p in itertools.permutations(range(5))
            if sum(p[i] > p[j] for i in range(5) for j in range(i + 1, 5)) % 2 == 0
        ]
        identity, two, three, five = tuple(range(5)), (1, 0, 3, 2, 4), (1, 2, 0, 3, 4), (1, 2, 3, 4, 0)

        def conj(p, g):
            inv = np.argsort(p)
            return tuple(p[g[inv[i]]] for i in range(5))

        classes = [{conj(p, g) for p in perms} for g in (identity, two, three, five)]
        classes.append(set(perms).difference(*classes))
        assert tuple(map(len, classes)) == (1, 15, 20, 12, 12)
        # Integer character arithmetic in Z[phi], phi^2 = phi + 1.
        ca = np.array([[1, 1, 1, 1, 1], [3, -1, 0, 0, 1], [3, -1, 0, 1, 0],
                       [4, 0, 1, -1, -1], [5, 1, -1, 0, 0]])
        cb = np.zeros_like(ca)
        cb[1, 3:] = [1, -1]
        cb[2, 3:] = [-1, 1]
        weights = np.array([len(c) for c in classes]) * ca[3] ** 4
        assert tuple(ca @ weights) == tuple(60 * m for m in MULT)
        assert not np.any(cb @ weights)
        assert sum(d * m for d, m in zip(REPS, MULT)) == D
        assert sum(m * m for m in MULT) == 1093

        helmert = np.zeros((5, 4))
        for j in range(4):
            helmert[:j + 1, j] = 1 / math.sqrt((j + 1) * (j + 2))
            helmert[j + 1, j] = -(j + 1) * helmert[0, j]
        self.group = {
            p: kron4(helmert.T @ helmert[np.argsort(p)]) for p in perms
        }
        self.generators = (self.group[three], self.group[five])
        closure = {identity}
        pending = [identity]
        while pending:
            p = pending.pop()
            for g in (three, five):
                pg = tuple(p[g[i]] for i in range(5))
                if pg not in closure:
                    closure.add(pg)
                    pending.append(pg)
        assert closure == set(perms)

        sums = np.stack([sum(self.group[p] for p in sorted(c)) for c in classes])
        rng = np.random.default_rng(24084)
        ordered = np.stack([self.group[p] for p in perms])
        x, y = np.einsum("ij,jkl->ikl", rng.normal(size=(2, 60)), ordered)
        x = (x + x.T) / 2
        rows = []
        self.slices = []
        cursor = 0
        chars = ca + ((1 + math.sqrt(5)) / 2) * cb
        min_gap, min_align = math.inf, math.inf
        for d, m, char in zip(REPS, MULT, chars):
            proj = (d / 60) * np.einsum("i,ijk->jk", char, sums)
            ev, q = np.linalg.eigh((proj + proj.T) / 2)
            k = d * m
            assert np.max(np.abs(ev[-k:] - 1)) < 1e-10
            assert np.max(np.abs(ev[:-k])) < 1e-10
            z = q[:, -k:]
            ev, q = np.linalg.eigh(z.T @ x @ z)
            ev = ev.reshape(d, m)
            assert np.max(np.ptp(ev, axis=1)) < 1e-10
            if d > 1:
                min_gap = min(min_gap, float(np.min(np.diff(ev.mean(axis=1)))))
                assert min_gap > 1e-5
            eigenspaces = np.split(z @ q, d, axis=1)
            rows.append(eigenspaces[0])
            for w in eigenspaces[1:]:
                overlap = w.T @ y @ eigenspaces[0]
                s = np.linalg.svd(overlap, compute_uv=False)
                min_align = min(min_align, float(s[-1]))
                assert s[-1] > 1e-5 and s[0] - s[-1] < 1e-10
                rows.append(w @ polar(overlap))
            self.slices.append(slice(cursor, cursor + k))
            cursor += k
        self.q = np.concatenate(rows, axis=1)
        self.basis_resid = norm(self.q.T @ self.q - EYE)
        self.generator_resid = 0.0
        for g in self.generators:
            a = self.q.T @ g @ self.q
            b = np.zeros_like(a)
            for d, m, sl in zip(REPS, MULT, self.slices):
                r = np.einsum("aibi->ab", a[sl, sl].reshape(d, m, d, m)) / m
                b[sl, sl] = np.kron(r, np.eye(m))
            self.generator_resid = max(self.generator_resid, norm(a - b))
        assert max(self.basis_resid, self.generator_resid) < 1e-9
        self.basis_stats = dict(basis_residual=self.basis_resid, generator_block_residual=self.generator_resid,
                                min_copy_eigengap=min_gap, min_alignment_singular=min_align)
        self.qc = self.q.astype(complex)

    def blocks(self, matrix):
        a = self.qc.T @ matrix @ self.qc
        return tuple(
            np.einsum("aiaj->ij", a[sl, sl].reshape(d, m, d, m)) / d
            for d, m, sl in zip(REPS, MULT, self.slices)
        )

    def matrix(self, blocks):
        b = np.zeros((D, D), complex)
        for u, d, m, sl in zip(blocks, REPS, MULT, self.slices):
            for offset in range(sl.start, sl.stop, m):
                b[offset:offset + m, offset:offset + m] = u
        return self.qc @ b @ self.qc.T

    def defects(self, state, cut):
        a = 16 * P.flatten(state, P.cuts[cut])
        return {
            "commutator": max(norm(a @ g - g @ a) / 16 for g in self.generators),
            "protected_gram": norm(a @ a.conj().T - EYE) / 16,
        }

    def project(self, state, cut):
        b = self.blocks(P.flatten(state, P.cuts[cut]))
        overlap = math.sqrt(sum(d * norm(u) ** 2 for d, u in zip(REPS, b)))
        return tuple(map(polar, b)), overlap


class Search:
    def __init__(self, a5, cut=None):
        self.a5, self.cut = a5, cut
        self.cuts = [i for i in range(len(P.cuts)) if i != cut]

    def state(self, x):
        if self.cut is None:
            return x
        return P.unflatten(self.a5.matrix(x) / 16, P.cuts[self.cut])

    def tangent(self, x, g):
        if self.cut is None:
            return g - np.vdot(x, g).real * x
        result = []
        for u, h in zip(x, g):
            z = u.conj().T @ h
            result.append(u @ ((z - z.conj().T) / 2))
        return tuple(result)

    def inner(self, x, y):
        if self.cut is None:
            return np.vdot(x, y).real
        return sum(d * np.vdot(a, b).real for d, a, b in zip(REPS, x, y)) / D

    def add(self, x, y, alpha):
        if self.cut is None:
            return x + alpha * y
        return tuple(a + alpha * b for a, b in zip(x, y))

    def retract(self, x, direction, step):
        y = self.add(x, direction, step)
        return unit(y) if self.cut is None else tuple(map(polar, y))

    def cut_terms(self, x):
        state = self.state(x)
        matrices, grams, errors = [], [], []
        for i in self.cuts:
            cut = P.cuts[i]
            a = 16 * P.flatten(state, cut)
            g = a @ a.conj().T - EYE
            errors.append(np.vdot(g, g).real / D)
            matrices.append(a)
            grams.append(g)
        return matrices, grams, np.array(errors)

    def evaluate(self, x, tau, grad=True, terms=None):
        matrices, grams, errors = self.cut_terms(x) if terms is None else terms
        f = float(tau * logsumexp(errors / tau))
        maximum = math.sqrt(float(errors.max()))
        if not grad:
            return f, maximum, None
        gradient = np.zeros(SHAPE, complex)
        for i, a, g, weight in zip(self.cuts, matrices, grams, np.exp((errors - f) / tau)):
            if weight > 1e-15:
                gradient += (weight / 4) * P.unflatten(g @ a, P.cuts[i])
        if self.cut is not None:
            gradient = tuple(16 * b for b in self.a5.blocks(P.flatten(gradient, P.cuts[self.cut])))
        return f, maximum, self.tangent(x, gradient)


def graph_state():
    """The H21 adjacency, synthesized rather than loaded as a warm-state file."""
    b = np.array([list(map(int, r)) for r in ("0023", "0001", "2003", "3130")])
    c = np.array([list(map(int, r)) for r in ("3231", "2332", "3332", "1222")])
    adjacency = np.block([[b, c], [c, b]])
    mul = np.array([[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]])
    x = np.indices(SHAPE, dtype=np.uint8).reshape(8, -1)
    parity = np.zeros(x.shape[1], dtype=np.uint8)
    for i, j in itertools.combinations(range(8), 2):
        parity ^= (mul[adjacency[i, j], mul[x[i], x[j]]] >> 1).astype(np.uint8)
    return ((1.0 - 2.0 * parity) / D).reshape(SHAPE)


def fingerprint(state, full=False):
    # Diagnostic spectra, not the score used for ranking or saving.
    errors, ranks, minima, spectra = [], [], [], []
    for cut in P.cuts:
        s = np.linalg.svd(16 * P.flatten(state, cut), compute_uv=False)
        errors.append(norm(s**2 - 1) / 16)
        ranks.append(int(np.count_nonzero(s > 1e-8)))
        minima.append(float(s[-1]))
        spectra.append(np.asarray(np.rint(s * 1e7), dtype="<i4").tobytes())
    raw = b"".join(sorted(spectra))
    info = dict(svd_max_discrepancy=abs(max(errors) - P.metrics(state)["max_err"]),
                spectrum_fingerprint=hashlib.sha256(raw).hexdigest()[:20],
                cut_errors_svd=errors, ranks=ranks)
    if full:
        info["scaled_smin"] = minima
    return info


def controls(a5, rng):
    search = Search(a5, 0)
    bell = search.state(tuple(np.eye(m) for m in MULT))
    expected = P.unflatten(EYE / 16, P.cuts[0])
    assert norm(bell - expected) < 1e-11
    bell_score = P.metrics(bell)["max_err"]
    assert abs(bell_score - math.sqrt(255)) < 1e-10
    z = normal(rng, (D, D)) / D
    actual = a5.matrix(a5.blocks(z))
    explicit = sum(g @ z @ g.T for g in a5.group.values()) / 60
    twirl_resid = norm(actual - explicit)
    assert twirl_resid < 1e-10
    graph = graph_state()
    graph_info = fingerprint(graph)
    assert sum(error < 1e-10 for error in graph_info["cut_errors_svd"]) == 34
    assert graph_info["svd_max_discrepancy"] < 1e-10
    u = tuple(polar(normal(rng, (m, m))) for m in MULT)
    defects = a5.defects(search.state(u), 0)
    assert max(defects.values()) < 1e-10
    derivative_errors = []
    for s, x, direction in (
        (search, u, tuple(normal(rng, (m, m)) for m in MULT)),
        (Search(a5), search.state(u), normal(rng, SHAPE) / D),
    ):
        direction = s.tangent(x, direction)
        f, m, g = s.evaluate(x, .05)
        assert abs(m - P.metrics(s.state(x))["max_err"]) < 1e-10
        eps = 2e-6
        plus = s.evaluate(s.retract(x, direction, eps), .05, grad=False)[0]
        minus = s.evaluate(s.retract(x, direction, -eps), .05, grad=False)[0]
        error = abs((plus - minus) / (2 * eps) - s.inner(g, direction))
        assert error < 2e-7
        derivative_errors.append(float(error))
    return dict(multiplicities=MULT, parameters=1093, group_order=60, bell_max=bell_score,
                twirl_residual=twirl_resid, graph_max=P.metrics(graph)["max_err"],
                graph_flat_cuts=34, derivatives=derivative_errors, **defects, **a5.basis_stats)


def optimize(s, x, temps, iters, deadline, observe):
    count, best_x, best_m = 0, x, math.inf
    for tau in temps:
        if time.monotonic() >= deadline:
            break
        f, m, g = s.evaluate(x, tau)
        direction, old_step = s.add(g, g, -2), 0.2
        if m < best_m:
            best_x, best_m = x, m
            observe(x, m)
        for j in range(iters):
            if time.monotonic() >= deadline or s.inner(g, g) < 1e-14:
                break
            slope = s.inner(g, direction)
            step = min(2.0, old_step * 1.5)
            for _ in range(10):
                y = s.retract(x, direction, step)
                terms = s.cut_terms(y)
                trial_f, _, _ = s.evaluate(y, tau, grad=False, terms=terms)
                if trial_f <= f + 1e-4 * step * slope:
                    break
                if time.monotonic() >= deadline:
                    return best_x, count
                step *= 0.5
            else:
                break
            fn, mn, gn = s.evaluate(y, tau, terms=terms)
            count += 1
            if mn < best_m:
                best_x, best_m = y, mn
                observe(y, mn)
            diff = s.add(gn, s.tangent(y, g), -1)
            beta = min(2.0, max(0.0, s.inner(gn, diff) / s.inner(g, g)))
            direction = s.add(s.add(gn, gn, -2), s.tangent(y, direction), beta)
            if s.inner(gn, direction) > -0.1 * s.inner(gn, gn) or j % 12 == 11:
                direction = s.add(gn, gn, -2)
            x, f, g, old_step = y, fn, gn, step
        x = best_x
    return best_x, count


def gauge(state, rng, shared):
    u = polar(normal(rng, (4, 4)))
    for j in range(8):
        v = u if shared else polar(normal(rng, (4, 4)))
        state = np.moveaxis(np.tensordot(v, state, axes=(1, j)), 0, j)
    return state


def atomic_save(out, name, state):
    temp = out / (name + ".part")
    with temp.open("wb") as f:
        np.save(f, state)
        f.flush()
    temp.replace(out / name)


class Run:
    def __init__(self, out, start, notebook):
        self.out, self.start, self.notebook = out, start, notebook
        self.log = (out / "progress.jsonl").open("a", encoding="utf-8", buffering=1)
        self.best = dict(overall=math.inf, family=math.inf, release=math.inf)
        self.family = None
        self.counts = Counter()

    def event(self, event, **fields):
        self.log.write(json.dumps(dict(event=event, elapsed=round(time.monotonic() - self.start, 3),
                                       **fields), allow_nan=False) + "\n")

    def note(self, text):
        if self.notebook:
            with (HERE / "notebook.md").open("a", encoding="utf-8") as f:
                f.write("\n" + text + "\n")

    def consider(self, s, x, label, stage, guard=None):
        if guard is not None and guard > max(self.best[stage], self.best["overall"]) + 1e-10:
            return
        state = unit(s.state(x))
        score = P.metrics(state)["max_err"]
        if score < self.best["overall"]:
            self.best["overall"] = score
            atomic_save(self.out, "best_state.npy", state)
            self.event("global_best", source=label, stage=stage, score=score,
                       below_threshold=score < THRESHOLD)
            if score < THRESHOLD:
                self.note(f"- **Verified (re-scored):** new overall best `{score:.16g}` from `{label}`. "
                          "Reproduce with the job and rescore `best_state.npy` using the engine command above.")
        if stage != "overall" and score < self.best[stage]:
            self.best[stage] = score
            if stage == "family":
                self.family = (s.cut, x, label)
            atomic_save(self.out, f"best_{stage}.npy", state)
            checks = s.a5.defects(state, s.cut) if stage == "family" else {}
            if checks:
                assert max(checks.values()) < 1e-9
            self.event("stage_best", stage=stage, source=label, cut=s.cut, score=score, **checks)

    def endpoint(self, s, x, label, stage, steps):
        state = unit(s.state(x))
        score = P.metrics(state)["max_err"]
        self.counts[f"{stage}_endpoints"] += 1
        self.counts[f"{stage}_steps"] += steps
        self.event("endpoint", stage=stage, cut=s.cut, source=label, steps=steps, score=score,
                   **fingerprint(state))
        return score

    def summary(self, event):
        self.event(event, best={k: v for k, v in self.best.items() if math.isfinite(v)},
                   counts=dict(self.counts))


def work(args, run):
    a5 = A5()
    tests = controls(a5, np.random.default_rng(args.seed + 1))
    run.event("controls", **tests)
    run.note(f"- **Verified (exact / re-scored):** job controls passed; character multiplicities `{MULT}`, "
             f"dimension 1093; Bell control `{tests['bell_max']:.12g}`; graph control `{tests['graph_max']:.12g}`. "
             "Reproduce with `--smoke`; see the `controls` record.")
    if args.controls_only:
        return
    rng = np.random.default_rng(args.seed)
    start = run.start
    screen_end = start + (16 if args.smoke else 150)
    family_end = start + (42 if args.smoke else 1560)
    release_end = start + (62 if args.smoke else 2520)
    full = Search(a5)
    warm = {}
    digests = set()
    for label, path in (("record", ROOT / "evo" / "best_state.npy"),
                        ("shared", HERE.parent / "shared_best.npy")):
        if label == "shared" and not path.is_file():
            continue
        state = unit(np.asarray(np.load(path, allow_pickle=False), dtype=complex).reshape(SHAPE))
        digest = hashlib.sha256(state.tobytes()).hexdigest()
        score = P.metrics(state)["max_err"]
        run.event("warm", source=label, score=score, sha256=digest, duplicate=digest in digests)
        if digest not in digests:
            digests.add(digest)
            warm[label] = state
            run.consider(full, state, label, "overall")

    graph = graph_state()
    cuts = [0, 16, 34] if args.smoke else list(range(len(P.cuts)))
    pool = []

    def screen(label, kind, cut, blocks, projection_norm=None):
        s = Search(a5, cut)
        score = P.metrics(s.state(blocks))["max_err"]
        pool.append((score, label, kind, cut, blocks))
        run.counts[f"screen_{kind}"] += 1
        run.event("screen", source=label, kind=kind, cut=cut, score=score, projection_norm=projection_norm)
        run.consider(s, blocks, label, "family", score)

    def project(label, kind, state, cut):
        blocks, overlap = a5.project(state, cut)
        screen(label, kind, cut, blocks, overlap)

    for cut in cuts:
        for label, state in warm.items():
            project(f"{label}-raw-{cut}", label, state, cut)
        project(f"graph-{cut}", "graph", graph, cut)
        if time.monotonic() >= screen_end:
            break
    for j in range(4 if args.smoke else 48):
        if time.monotonic() >= screen_end:
            break
        cut = cuts[j % len(cuts)]
        kind = ("haar", "orthogonal", "near-bell", "mixed-gauge", "shared-gauge", "permutation")[j % 6]
        label = f"{kind}-{j}"
        if kind.endswith("gauge"):
            name = list(warm)[(j // 6) % len(warm)]
            project(f"{name}-{label}", kind, gauge(warm[name], rng, kind == "shared-gauge"), cut)
            continue
        if kind == "permutation":
            axes = tuple(rng.permutation(4))
            perm = np.arange(D).reshape((4,) * 4).transpose(axes).ravel()
            blocks = tuple(map(polar, a5.blocks(EYE[:, perm])))
        elif kind == "orthogonal":
            blocks = tuple(polar(rng.normal(size=(m, m))) for m in MULT)
        elif kind == "near-bell":
            blocks = tuple(polar(np.eye(m) + 0.55 * normal(rng, (m, m)) / math.sqrt(m)) for m in MULT)
        else:
            blocks = tuple(polar(normal(rng, (m, m))) for m in MULT)
        screen(label, kind, cut, blocks)
    run.summary("screen_done")

    # Take the best member of each source class before spending on a second start.
    pool.sort(key=lambda item: item[0])
    first = list({entry[2]: entry for entry in reversed(pool)}.values())
    first.sort(key=lambda item: item[0])
    used = {entry[1] for entry in first}
    queue = first + [entry for entry in pool if entry[1] not in used]
    archive = []
    idx = 0
    while time.monotonic() < family_end:
        completed = run.counts["family_endpoints"]
        branch = archive and (idx == len(queue) or (
            idx >= len(first) and (completed % 3 == 2 or time.monotonic() > family_end - 240)
        ))
        if idx < len(queue) and not branch:
            _, label, kind, cut, x = queue[idx]
            idx += 1
            temps = (.06, .018, .005)
            iters = 3 if args.smoke else 24
        elif archive:
            keep = min(len(archive), 6)
            rank = 0 if completed % 4 == 0 else (completed // 3) % keep
            _, parent, kind, cut, x = archive[rank]
            label = f"branch-{completed}-{parent}"
            if completed % 4 != 0:
                eps = (.05, .12, .24)[completed % 3]
                x = tuple(polar(u + eps * normal(rng, u.shape) / math.sqrt(len(u))) for u in x)
            run.counts["family_branches"] += 1
            temps, iters = (.008, .002, .0005), 48
        else:
            break
        s = Search(a5, cut)
        local_end = min(family_end, time.monotonic() + (8 if args.smoke else 43))
        x, steps = optimize(s, x, temps, iters, local_end,
                            lambda q, m: run.consider(s, q, label, "family", m))
        score = run.endpoint(s, x, label, "family", steps)
        archive.append((score, label, kind, cut, x))
        archive.sort(key=lambda item: item[0])
        del archive[16:]
        if args.smoke and run.counts["family_endpoints"] >= 2:
            break

    cut, x, label = run.family
    s = Search(a5, cut)
    state = unit(s.state(x))
    run.event("family_final", source=label, score=P.metrics(state)["max_err"], cut=cut,
              **a5.defects(state, cut), **fingerprint(state, full=True))
    run.summary("floor_study")
    run.note(f"- **Numerical floor study:** family minimum {run.best['family']:.12g} "
             f"with {dict(run.counts)}; this is a sampled minimum, not a lower bound. "
             "Reproduce with the job command; see `floor_study` and `family_final`.")

    entries = [(label, state)] + [(name, Search(a5, c).state(q)) for _, name, _, c, q in archive[:5]
                                  if name != label]
    best_release = None
    for i in itertools.count():
        if time.monotonic() >= release_end:
            break
        if i < len(entries):
            name, x = entries[i]
            x = unit(x)
        else:
            name = f"refine-{i}"
            x = best_release[1]
            if i % 3:
                x = unit(x + (.012 if i % 3 == 1 else .045) * unit(normal(rng, SHAPE)))
        name = f"release-{name}"
        run.consider(full, x, name, "release")
        deadline = min(release_end, time.monotonic() + (8 if args.smoke else 105))
        temps = (.024, .007, .002, .0006) if i < len(entries) else (.006, .0018, .00045, .00012)
        x, steps = optimize(full, x, temps, 3 if args.smoke else 100, deadline,
                            lambda q, m: run.consider(full, q, name, "release", m))
        score = run.endpoint(full, x, name, "release", steps)
        if best_release is None or score < best_release[0]:
            best_release = (score, x)
        if args.smoke:
            break
    if best_release is not None:
        state = unit(best_release[1])
        run.event("release_final", score=P.metrics(state)["max_err"], **fingerprint(state, full=True))
    run.summary("finished")
    run.note(f"- **Verified (re-scored):** final minima `{run.best}`; counts `{dict(run.counts)}`. "
             "Reproduce with the job command and rescore the saved artifacts. "
             "Final SVD cross-checks and cut fingerprints are in `progress.jsonl`.")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--controls-only", action="store_true")
    parser.add_argument("--seed", type=int, default=2401093)
    args = parser.parse_args()
    out = HERE / "smoke" if args.smoke or args.controls_only else HERE
    out.mkdir(exist_ok=True)
    run = Run(out, time.monotonic(), out == HERE)
    try:
        with threadpool_limits(limits=4, user_api="blas"):
            run.event("start", seed=args.seed, smoke=args.smoke, controls_only=args.controls_only)
            work(args, run)
    except Exception as exc:
        run.event("failure", type=type(exc).__name__, message=str(exc))
        raise
    finally:
        run.log.close()


if __name__ == "__main__":
    main()
