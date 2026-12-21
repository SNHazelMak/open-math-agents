"""H31: rectangular minimax after each ququint-to-ququart compression."""

import argparse
import itertools
import json
import math
import os
from pathlib import Path
import sys
import time

import numpy as np
from scipy.optimize import minimize
from scipy.special import logsumexp

TEAM = Path(__file__).resolve().parent
ROOT = TEAM.parents[2]
sys.path.insert(0, str(ROOT))
from engine.core import Problem

EDGES = "3232012124230322342322334344"
ORDERS = (tuple(range(8)), (7, 3, 5, 1, 6, 2, 4, 0))
RECORD = 2 * math.sqrt(3) - 3
PROBLEM = Problem(8, 4)
CUTS = tuple((tuple(a), tuple(b)) for a, b in PROBLEM.cuts)
TRIPLES = tuple(itertools.combinations(range(8), 3))
COMMAND = rf"python -B {Path(__file__).resolve().relative_to(ROOT)}"
WITNESS_CUT = ((0, 2, 4, 5), (1, 3, 6, 7))


def normalize(x):
    return x / np.linalg.norm(x)


def field_rank(matrix):
    a = matrix.copy()
    rank = 0
    for col in range(a.shape[1]):
        rows = np.flatnonzero(a[rank:, col] % 5)
        if not len(rows):
            continue
        pivot = rank + rows[0]
        a[[rank, pivot]] = a[[pivot, rank]]
        a[rank] = a[rank] * pow(int(a[rank, col]), -1, 5) % 5
        for j in range(rank + 1, len(a)):
            a[j] = (a[j] - a[j, col] * a[rank]) % 5
        rank += 1
    return rank


def graph_parent():
    edges = tuple(zip(itertools.combinations(range(8), 2), map(int, EDGES), strict=True))
    adjacency = np.zeros((8, 8), dtype=int)
    grid = np.ogrid[(slice(0, 5),) * 8]
    phase = np.zeros((5,) * 8, dtype=np.int16)
    for (a, b), weight in edges:
        adjacency[a, b] = adjacency[b, a] = weight
        phase += weight * grid[a] * grid[b]
    ranks = [field_rank(adjacency[np.ix_(a, b)]) for a, b in CUTS]
    if ranks != [4] * 35:
        raise ValueError(f"F5 graph cut ranks: {ranks}")
    assert tuple(np.array([0, 4, 0, 1]) @ adjacency[np.ix_(*WITNESS_CUT)] % 5) == (1, 0, 0, 0)
    return np.exp(2j * np.pi * (phase % 5) / 5) / 625, ranks


def compression_directions():
    phases = np.exp(2j * np.pi * np.outer(np.arange(5), np.arange(5)) / 5)
    bases = (("C", np.eye(5, dtype=np.complex128)), ("F", phases / np.sqrt(5)))
    return {
        f"{tag}{j}": np.delete(basis.conj().T, j, axis=0)
        for tag, basis in bases
        for j in range(5)
    }


DIRECTIONS = compression_directions()


def compress(x, site, coiso):
    result = np.tensordot(coiso, x, axes=(1, site))
    return np.ascontiguousarray(np.moveaxis(result, 0, site))


class Rectangular:
    def __init__(self, shape):
        self.shape = shape
        self.cuts = []
        for a, b in CUTS:
            m, n = (math.prod(shape[j] for j in side) for side in (a, b))
            if m > n:
                a, b, m, n = b, a, n, m
            order = a + b
            self.cuts.append((order, tuple(np.argsort(order)), m, n))

    def evaluate(self, x, tau=None, original_norm=1):
        residuals, data = [], []
        for order, inverse, m, n in self.cuts:
            matrix = x.transpose(order).reshape(m, n)
            error = m * (matrix @ matrix.conj().T)
            error.flat[::m + 1] -= 1
            residuals.append(np.vdot(error, error).real / m)
            if tau is not None:
                data.append((matrix, error, order, inverse))
        squared = np.asarray(residuals)
        if tau is None:
            return np.sqrt(squared)
        scaled = squared / tau
        offset = logsumexp(scaled)
        gradient = np.zeros(self.shape, dtype=np.complex128)
        for weight, (matrix, error, order, inverse) in zip(np.exp(scaled - offset), data):
            if weight > 1e-14:
                term = (error @ matrix).reshape(tuple(self.shape[i] for i in order))
                gradient += (4 * weight) * term.transpose(inverse)
        gradient -= np.vdot(x, gradient).real * x
        return tau * (offset - math.log(len(squared))), gradient / original_norm, math.sqrt(squared.max())


def fingerprint(x):
    result = {}
    for triple in TRIPLES:
        other = tuple(j for j in range(8) if j not in triple)
        a = x.transpose(triple + other).reshape(64, -1)
        error = 64 * (a @ a.conj().T)
        error.flat[::65] -= 1
        error = float(np.linalg.norm(error) / 8)
        if error > 1e-8:
            result["".join(map(str, triple))] = error
    return {"triples_gt_1e-8": result, "count_gt_1e-3": sum(v > 1e-3 for v in result.values())}


class Log:
    def __init__(self, path, start):
        self.file = path.open("w", encoding="utf-8", buffering=1)
        self.start = start

    def __call__(self, event, **fields):
        print(json.dumps({"t": round(time.monotonic() - self.start, 3), "event": event, **fields}),
              file=self.file, flush=True)


class Tracker:
    def __init__(self, log, save):
        self.log = log
        self.save = save
        self.best = math.inf
        self.best_state = None
        self.group_scores = {}
        self.measurements = {}

    def measure(self, x, source, group):
        x = normalize(x)
        score = PROBLEM.metrics(x)["max_err"]
        self.measurements[group] = self.measurements.get(group, 0) + 1
        self.group_scores[group] = min(score, self.group_scores.get(group, math.inf))
        if score < self.best:
            self.best = score
            self.best_state = x
            accepted = score < RECORD
            if accepted and self.save:
                dest = TEAM / "best_state.npy"
                scratch = dest.with_suffix(".npy.partial")
                with scratch.open("wb") as file:
                    np.save(file, x, allow_pickle=False)
                os.replace(scratch, dest)
            self.log("best", source=source, group=group, max_err=score,
                     checkpoint_written=accepted and self.save,
                     tournament_improvement=score <= RECORD - 1e-6, ame_candidate=score < 1e-9)
        return score


class TimeUp(Exception):
    pass


def fit(x, deadline, tau, log, source, group, tracker=None, maxiter=1000):
    problem = Rectangular(x.shape)
    best = np.ascontiguousarray(normalize(x), dtype=np.complex128)
    is_final = tracker is not None
    score = tracker.measure(best, source, group) if is_final else float(problem.evaluate(best).max())
    evaluations = 0
    successes = 0
    started = time.monotonic()
    proxy_best = score

    def objective(raw):
        nonlocal best, score, evaluations, successes, proxy_best
        if time.monotonic() >= deadline:
            raise TimeUp
        state = raw.view(np.complex128).reshape(problem.shape)
        length = np.linalg.norm(state)
        state = state / length
        loss, gradient, proxy = problem.evaluate(state, tau, length)
        evaluations += 1
        if proxy < proxy_best:
            proxy_best = proxy
            candidate_score = tracker.measure(state, source, group) if is_final else proxy
            if candidate_score < score:
                best, score = state, candidate_score
                successes += 1
        return loss, gradient.ravel().view(np.float64)

    reason, iterations = "skip", None
    if time.monotonic() < deadline and (is_final or score > 1e-10):
        try:
            opt = minimize(objective, best.ravel().view(np.float64), jac=True, method="L-BFGS-B",
                           options={"maxiter": maxiter, "maxcor": 6, "ftol": 1e-12, "gtol": 1e-9})
            reason, iterations = str(opt.message), int(opt.nit)
        except TimeUp:
            reason = "budget"
    fields = {"max_err" if is_final else "rect_max": score}
    log("fit", source=source, group=group, shape=problem.shape, tau=tau, evaluations=evaluations,
        improvements=successes, iterations=iterations, reason=reason,
        elapsed=round(time.monotonic() - started, 3), **fields)
    return best, score, evaluations


def endpoint(log, name, group, state, score, **fields):
    log("endpoint", name=name, group=group, max_err=score, **fingerprint(state), **fields)


def controls(parent, ranks, log):
    parent_err = Problem(8, 5).metrics(parent)["max_err"]
    assert parent_err < 1e-10, parent_err
    log("parent_control", ranks=ranks, max_err=parent_err)
    for site, direction in ((0, "C0"), (7, "F3")):
        coiso = DIRECTIONS[direction]
        projected = compress(parent, site, coiso)
        ps = float(np.linalg.norm(projected) ** 2)
        rect = Rectangular(projected.shape)
        err = float(rect.evaluate(normalize(projected)).max())
        assert all(m == 500 and n == 625 and site in order[:4] for order, _, m, n in rect.cuts)
        assert abs(ps - .8) < 1e-12 and err < 1e-10, (ps, err)
        assert np.linalg.norm(coiso @ coiso.conj().T - np.eye(4)) < 1e-12
        log("first_compression_control", site=site, direction=direction, success_probability=ps, rect_max=err)

    two = normalize(compress(compress(parent, 0, DIRECTIONS["C0"]), 1, DIRECTIONS["C0"]))
    index = CUTS.index(WITNESS_CUT)
    order, _, m, n = Rectangular(two.shape).cuts[index]
    matrix = two.transpose(order).reshape(m, n)
    gram = m * (matrix @ matrix.conj().T) - np.eye(m)
    err = float(np.linalg.norm(gram) / math.sqrt(m))
    assert m == n == 500 and abs(err - .5) < 1e-12
    log("second_compression_witness", directions=["C0", "C0"], cut=WITNESS_CUT, rect_error=err)

    rng = np.random.default_rng(3141)
    shape = (2, 3, 2, 3, 2, 3, 2, 3)
    x = rng.normal(size=shape) + 1j * rng.normal(size=shape)
    h = normalize(rng.normal(size=shape) + 1j * rng.normal(size=shape))
    length = np.linalg.norm(x)
    rect = Rectangular(shape)
    tau = 0.09
    _, g, _ = rect.evaluate(x / length, tau, length)
    step = 1e-4
    plus = rect.evaluate(normalize(x + step * h), tau)[0]
    minus = rect.evaluate(normalize(x - step * h), tau)[0]
    finite_difference = (plus - minus) / (2 * step)
    analytic = np.vdot(g, h).real
    assert abs(finite_difference - analytic) < 1e-7 * max(abs(analytic), 1e-3), (finite_difference, analytic)
    log("gradient_control", finite_difference=finite_difference, analytic=analytic)

    incumbent = normalize(np.load(ROOT / "evo" / "best_state.npy", allow_pickle=False))
    reference = PROBLEM.metrics(incumbent)["max_err"]
    rectangular = float(Rectangular(incumbent.shape).evaluate(incumbent).max())
    assert abs(reference - RECORD) < 1e-10 and abs(reference - rectangular) < 1e-12
    assert len(fingerprint(incumbent)["triples_gt_1e-8"]) == 8
    endpoint(log, "incumbent_control", "reference", incumbent, reference, objective_agreement=rectangular - reference)


def continue_order(parent, order, deadline, log, tracker, smoke):
    x = parent
    choices = {}
    group = "continuation"
    branch = "".join(map(str, order))
    names = ("C0", "F3") if smoke else tuple(DIRECTIONS)
    screen_total = evaluation_total = 0
    for stage, site in enumerate(order, 1):
        name = f"{branch}/stage{stage}/site{site}"
        began = time.monotonic()
        stage_deadline = began + max(0, deadline - began) / (9 - stage)
        shape = list(x.shape)
        shape[site] = 4
        rect = Rectangular(tuple(shape))
        scores = {}
        best_score = math.inf
        for key in names:
            y = normalize(compress(x, site, DIRECTIONS[key]))
            score = (tracker.measure(y, f"{name}/{key}", group) if stage == 8
                     else float(rect.evaluate(y).max()))
            scores[key] = score
            if score < best_score - 1e-12:
                best_x, best_score, chosen = y, score, key
        key = "max_err" if stage == 8 else "rect_max"
        log("screen", source=name, shape=shape, scores=scores, score_key=key,
            tested=len(scores), chosen=chosen)
        screen_total += len(scores)
        choices[site] = chosen
        if stage == 1:
            assert max(scores.values()) < 1e-10
            x = best_x
        else:
            tau = max(0.012, 0.10 * best_score ** 2)
            x, _, num = fit(best_x, stage_deadline, tau, log, name, group,
                            tracker if stage == 8 else None, maxiter=1 if smoke else 1000)
            evaluation_total += num
    score = tracker.measure(x, branch, group)
    endpoint(log, f"{branch}/rectangular_endpoint", group, x, score,
             choices=choices, screens=screen_total, evaluations=evaluation_total)
    return x, choices


def direct_pool(parent, choices, log, tracker, smoke):
    designs = [{i: key for i in range(8)} for key in (("C0", "F3") if smoke else DIRECTIONS)]
    designs += choices
    seen, pool = set(), []
    for recipe in designs:
        signature = tuple(recipe[i] for i in range(8))
        if signature in seen:
            continue
        seen.add(signature)
        x = parent
        for i, key in enumerate(signature):
            x = compress(x, i, DIRECTIONS[key])
        x = normalize(x)
        name = "direct/" + "-".join(signature)
        score = tracker.measure(x, name, "direct")
        pool.append((score, name, x))
    pool.sort(key=lambda row: row[0])
    log("direct_screen", tested=len(pool), scores={name: score for score, name, _ in pool})
    return [(name, x) for _, name, x in pool[:len(choices)]]


def polish(starts, deadline, log, group, tracker, smoke):
    for i, (name, x) in enumerate(starts):
        began = time.monotonic()
        allocation = max(0, deadline - began) / (len(starts) - i)
        taus = (0.02,) if smoke else (0.025, 0.009, 0.003, 0.001)
        evaluations = 0
        for j, tau in enumerate(taus, 1):
            x, score, num = fit(x, began + allocation * j / len(taus), tau,
                                log, name, group, tracker, maxiter=1 if smoke else 1000)
            evaluations += num
        endpoint(log, name, group, x, score, evaluations=evaluations, allocation=round(allocation, 3))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--seconds", type=float)
    args = parser.parse_args()
    budget = args.seconds if args.seconds is not None else (85 if args.smoke else 2640)
    start = time.monotonic()
    end = start + budget
    log = Log(TEAM / ("smoke.jsonl" if args.smoke else "progress.jsonl"), start)
    tracker = Tracker(log, save=not args.smoke)
    try:
        log("start", seconds=budget, smoke=args.smoke, orders=ORDERS, threshold=RECORD)
        parent, ranks = graph_parent()
        controls(parent, ranks, log)
        branches, choices = [], []
        continuation_end = start + .74 * budget
        for i, order in enumerate(ORDERS):
            began = time.monotonic()
            order_end = began + max(0, continuation_end - began) / (len(ORDERS) - i)
            x, recipe = continue_order(parent, order, order_end, log, tracker, args.smoke)
            choices.append(recipe)
            branches.append(("continuation/" + "".join(map(str, order)), x))
        direct = direct_pool(parent, choices, log, tracker, args.smoke)
        began = time.monotonic()
        match = max(0, end - began) / 2
        polish(branches, began + match, log, "continuation", tracker, args.smoke)
        polish(direct, time.monotonic() + match, log, "direct", tracker, args.smoke)
        log("floor", max_err=tracker.best, groups=tracker.group_scores,
            measurements=tracker.measurements, order_count=len(branches),
            direct_polishes=len(direct), threshold=RECORD, **fingerprint(tracker.best_state))
        if not args.smoke:
            with (TEAM / "notebook.md").open("a", encoding="utf-8") as notebook:
                notebook.write(
                    "\n## Unattended result\n\n"
                    f"- **Verified (re-scored):** Best observed max_err `{tracker.best:.16g}`; "
                    f"group floors `{tracker.group_scores}` after engine measurements `{tracker.measurements}`. "
                    f"Below record: `{tracker.best < RECORD}`; tournament margin met: "
                    f"`{tracker.best <= RECORD - 1e-6}`. Endpoint and best-state triple fingerprints "
                    f"are in `progress.jsonl`. This is not a lower bound. Reproduce: `{COMMAND}`.\n"
                )
    except Exception as error:
        log("exception", type=type(error).__name__, message=str(error))
        raise
    finally:
        log.file.close()


if __name__ == "__main__":
    main()
