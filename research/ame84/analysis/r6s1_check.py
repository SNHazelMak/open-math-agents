"""Check sphere derivatives, benchmark one iteration, and characterize parent seeds."""

import json
import sys
import time
from pathlib import Path

import numpy as np
from threadpoolctl import threadpool_limits

from engine.core import Problem
from strategies.r3s2 import _enumerator
from strategies.r6s1 import _Loss, _checkpoints, _norm, _tangent, _unit


def summarize(run):
    rows = json.loads((run / "summary.json").read_text(encoding="utf-8"))
    starts = []
    for r in rows:
        suffix = f"n{r['n']}_d{r['d']}_s{r['seed']}"
        track = [json.loads(line) for line in (run / f"traj_{suffix}.jsonl").read_text().splitlines()]
        if r.get("expected_exists"):
            starts.append((track[0]["max_err"], next(t["max_err"] for t in track if t["phase"] == "start")))
        if r.get("validation"):
            continue
        head, last = next(t for t in track if t["phase"] == "start"), track[-1]
        previous = [t for t in track if t.get("grad_norm") is not None]
        source = run.parent / head["source"]
        p = Problem(r["n"], r["d"])
        with threadpool_limits(limits=1, user_api="blas"):
            candidate = _unit(np.load(run / f"state_{suffix}.npy", allow_pickle=False))
            op = _Loss(p)
            desc = _enumerator(p, candidate, op.err2(candidate.ravel()))
            overlap = None
            if source.is_file():
                a = _unit(np.load(source, allow_pickle=False))
                overlap = float(abs(np.vdot(a, candidate)) ** 2)
        print(json.dumps({"run": run.name, "seed": r["seed"], "source": head["source"],
                          "initial_error": head["max_err"],
                          "first": next(t["t"] for t in track if t["best_max_err"] <= last["best_max_err"]),
                          "elapsed_s": r["elapsed_s"], "end_gradient": previous[-1].get("grad_norm") if previous else None,
                          "last_descent": previous[-1] if previous else None, "best": last, "fidelity": overlap,
                          "weight_enumerators": desc,
                          "max_log_gap_s": max((b["t"] - a["t"] for a, b in zip(track, track[1:])), default=0)}))
    print(json.dumps({"run": run.name, "passed": sum(r.get("validation_ok", False) for r in rows), "count": len(rows),
                      "cpu_min": sum(r["elapsed_s"] for r in rows) / 60, "positive_start_ranges":
                          [list(map(float, (min(col), max(col)))) for col in zip(*starts)]}))


def main():
    if len(sys.argv) > 1:
        for path in sys.argv[1:]:
            summarize(Path(path))
        return
    start = time.perf_counter()
    rng = np.random.default_rng(816)
    with threadpool_limits(limits=1, user_api="blas"):
        for n, d in [(4, 3), (5, 2)]:
            problem = Problem(n, d)
            loss = _Loss(problem)
            x = problem.random_state(rng).ravel()
            v = _unit(_tangent(x, problem.random_state(rng).ravel()))
            tau, mu, h = 0.02, 0.13, 1e-5
            val, g, u = loss.value_grad(x, tau, mu, lambda: None)
            plus = loss.value_grad(_unit(x + h * v), tau, mu, lambda: None)[0]
            minus = loss.value_grad(_unit(x - h * v), tau, mu, lambda: None)[0]
            delta = abs((plus - minus) / (2 * h) - np.vdot(g, v).real)
            direct = np.max(abs(np.sqrt(u) - problem.cut_errors(x.reshape(problem.shape))))
            assert delta < 1e-8 and direct < 1e-12, (delta, direct)
            _, _, normal = loss.linearization(x)
            nv = normal(v, lambda: None)
            diff = sum(problem.D * _norm(
                problem.flatten(v.reshape(problem.shape), cut)
                @ problem.flatten(x.reshape(problem.shape), cut).conj().T
                + problem.flatten(x.reshape(problem.shape), cut)
                @ problem.flatten(v.reshape(problem.shape), cut).conj().T) ** 2
                       for cut in problem.cuts)
            assert abs(np.vdot(v, nv).real - diff) < 1e-10
            print(f"({n},{d}) value={val:.6g}, gradient diff={delta:.3g}, error diff={direct:.3g}")

        problem = Problem(8, 4)
        loss = _Loss(problem)
        for p in _checkpoints(problem)[:8]:
            x = _unit(np.load(p, allow_pickle=False).ravel())
            t = time.perf_counter()
            f, g, u = loss.value_grad(x, 0.02, 0.075, lambda: None)
            dt = time.perf_counter() - t
            spec = loss.spectrum(x)
            print(json.dumps({"seed": f"{p.parent.name}/{p.name}", "e_min": float(np.sqrt(u.min())),
                              "e_max": float(np.sqrt(u.max())), "two_sum_e2": float(2 * u.sum()),
                              "loss": f, "grad_norm": _norm(g), "eval_s": dt,
                              "spectrum_min": spec["schmidt_min_scaled"],
                              "near_null_cuts": sum(v > 0 for v in spec["near_null_per_cut"]),
                              "max_rank_deficit": max(spec["numerical_rank_deficit_per_cut"])}))
    print(f"elapsed={time.perf_counter() - start:.3f}s (1 BLAS thread)")


if __name__ == "__main__":
    main()
