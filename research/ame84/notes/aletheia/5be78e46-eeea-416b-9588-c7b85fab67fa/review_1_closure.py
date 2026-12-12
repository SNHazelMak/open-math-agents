"""Bounded unrestricted trial of necessary one-round closure cap cuts."""
import argparse
from collections import defaultdict
from itertools import combinations
import json

from pysat.solvers import Solver

from review_1_checks import overfull, rectangles
from search_star import HERE, I, SIDES, Model, comp, on


def closure_cuts(model, words, cross_check=False):
    actual = {w: t for w, t in zip(words, model.slots)}
    proof = {w: (expr, frozenset()) for w, expr in actual.items()}

    def agree(a, b, side):
        return {model.equal(a[i], b[i]) for i in side if a[i] != b[i]}

    def disagree(a, b, w, v):
        if any(bool(i) != bool(j) for i, j in zip(a, b)):
            return set()
        i = next(i for i in I if w[i] != v[i])
        return {-model.equal(a[i], b[i])}

    for s in SIDES:
        if 0 not in s:
            continue
        t = comp(s)
        groups = [defaultdict(list), defaultdict(list)]
        for w in sorted(actual):
            for side, by in zip((s, t), groups):
                by[on(w, side)].append(w)
        for x, a in actual.items():
            row, col = groups[0][on(x, s)], groups[1][on(x, t)]
            if len(row) != 2 or len(col) != 2:
                continue
            y, = (w for w in row if w != x)
            z, = (w for w in col if w != x)
            corner = "".join(z[i] if i in s else y[i] for i in I)
            if corner in actual:
                continue
            b, c = actual[y], actual[z]
            expr = tuple(c[i] if i in s else b[i] for i in I)
            guard = agree(a, b, s) | agree(a, c, t) | disagree(a, b, x, y) | disagree(a, c, x, z)
            previous = proof.get(corner)
            if previous is None or len(guard) < len(previous[1]):
                proof[corner] = expr, frozenset(guard)

    if cross_check:
        assert set(proof) - set(actual) == rectangles(set(actual))[1]
    violations = 0
    cuts = set()
    for s in SIDES:
        groups = defaultdict(list)
        for w in sorted(proof):
            groups[on(w, s)].append(w)
        for wlist in groups.values():
            if len(wlist) < 3:
                continue
            violations += 1
            for x, y, z in combinations(wlist, 3):
                (a, g), (b, h), (c, j) = (proof[w] for w in (x, y, z))
                guard = (g | h | j | agree(a, b, s) | agree(a, c, s)
                         | disagree(a, b, x, y) | disagree(a, c, x, z) | disagree(b, c, y, z))
                cuts.add(tuple(sorted(-k for k in guard)))
    if cross_check:
        assert violations == len(overfull(set(proof)))
    return len(proof) - len(actual), violations, cuts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=24)
    parser.add_argument("--budget", type=int, default=12000)
    args = parser.parse_args()
    model = Model()
    model.full_cap()
    start = len(model.clauses)
    print("unrestricted eager base before solve:",
          model.n, start, sum(map(len, model.clauses)), flush=True)
    hints = []
    for name in ("symmetric", "latin", "closed"):
        ws = json.loads((HERE / f"{name}_words.json").read_text(encoding="utf-8"))
        hints.append(model.witness(ws))

    cuts = set()
    for hint, expected in zip(hints, [(45, 260), (100, 584), (40, 160)]):
        words = model.decode(hint)
        missing, conflicts, new = closure_cuts(model, words, cross_check=True)
        assert (missing, conflicts) == expected
        digits = {t: next(i for i, p in enumerate(v, 1) if hint[p - 1] > 0)
                  for t, v in model.digits.items()}
        equal = {e: digits[x] == digits[y] for e, (x, y) in model.eq_gate.items()}
        assert all(all(equal[abs(lit)] != (lit > 0) for lit in clause) for clause in new)
        cuts.update(new)
    print("after three exact literal conflict audits, before first solve:",
          model.n, len(model.clauses) + len(cuts),
          sum(map(len, model.clauses)) + sum(map(len, cuts)), flush=True)
    with Solver(name="m22", bootstrap_with=model.clauses) as solver:
        solver.append_formula(sorted(cuts))
        solver.set_phases(hints[1])
        for i in range(1, args.rounds + 1):
            solver.conf_budget(args.budget)
            result = solver.solve_limited()
            if result is not True:
                print("call", i, "solver result", result, "; no exhaustion certified", flush=True)
                return
            words = model.decode(solver.get_model())
            assert not list(model.cap_errors(words))
            n = len(model.clauses)
            missing, conflicts, new = closure_cuts(model, words)
            print("call", i, "words", len(set(words)), "forced", missing,
                  "overfull fibres", conflicts, "cuts", len(new - cuts), flush=True)
            if not new:
                print("one-round cap survivor (distance, avoidance, phase and further closure unchecked):")
                print(json.dumps(sorted(set(words))))
                return
            solver.append_formula(model.clauses[n:])
            solver.append_formula(sorted(new - cuts))
            cuts.update(new)
    print("candidate limit reached; no exhaustion certified")


if __name__ == "__main__":
    main()
