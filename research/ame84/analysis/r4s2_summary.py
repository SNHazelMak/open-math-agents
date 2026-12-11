"""Check the trust-model gradient and summarize recorded r4s2 trajectories."""

import hashlib
import json
from pathlib import Path

import numpy as np
from threadpoolctl import threadpool_limits

from engine.core import Problem
from strategies.r1s3 import _GF
from strategies.r4s2 import _Loss, _tangent


def gradient_check():
    rng = np.random.default_rng(49)
    with threadpool_limits(limits=1):
        for n, d in [(4, 3), (7, 2)]:
            problem = Problem(n, d)
            loss = _Loss(problem, None)
            x = problem.random_state(rng).ravel()
            v = _tangent(x, problem.random_state(rng).ravel())
            v /= np.linalg.norm(v)
            _, grad, u = loss.grad(x, .028)
            eps = 1e-6
            pos = (x + eps * v) / np.sqrt(1 + eps**2)
            neg = (x - eps * v) / np.sqrt(1 + eps**2)
            fd = (loss.grad(pos, .028)[0] - loss.grad(neg, .028)[0]) / (2 * eps)
            derivative = np.vdot(v, grad).real
            assert np.allclose(u, problem.cut_errors(x.reshape(problem.shape))**2, atol=1e-13)
            assert np.isclose(fd, derivative, atol=1e-8)
            print(f"gradient check ({n},{d}): absolute directional error {abs(fd-derivative):.3g}")


def check_field_seed(n, d, record):
    problem = Problem(n, d)
    F = _GF(d)
    A = np.zeros((n, n), dtype=int)
    i, j = np.triu_indices(n, 1)
    A[i, j] = A[j, i] = record["graph_edges"]
    add, mul = np.array(F.add_t), np.array(F.mul_t)
    x = np.array(np.unravel_index(np.arange(problem.D), (d,) * problem.k))
    counts = []
    for S, T in problem.cuts:
        cross = A[np.ix_(S, T)]
        accum = np.zeros((problem.D, len(T)), dtype=int)
        for i in range(problem.k):
            accum = add[accum, mul[x[i, :, None], cross[i]]]
        counts.append(int(np.count_nonzero(np.all(accum == 0, axis=1))))
    assert counts == [d**k for k in record["rank_deficits"]]
    print("    exact kernel check:", counts.count(1), "perfect cuts;",
          "imperfect Schmidt ranks", [problem.D // c for c in counts if c != 1])


def summarize():
    newest = Path("strategies", "r4s2.py").read_bytes()
    print("strategy hash", hashlib.sha256(newest).hexdigest()[:10])
    total = 0
    for directory in sorted(Path("runs").glob("*_r4s2*")):
        summary = directory / "summary.json"
        if not summary.exists():
            continue
        rows = json.loads(summary.read_text(encoding="utf-8"))
        elapsed = sum(r["elapsed_s"] for r in rows)
        total += elapsed
        print(directory.name, "elapsed", elapsed, "hits", sum(r["hit"] for r in rows),
              "hash", hashlib.sha256((directory / "strategy.py").read_bytes()).hexdigest()[:10])
        if "validate" in directory.name:
            assert all(r["status"] == "ok" for r in rows)
            print("  validation", sum(r["validation_ok"] for r in rows), "/", len(rows))
        for r in rows:
            if "validate" in directory.name and not (r["n"] == 6 and r["d"] == 4):
                continue
            log = directory / f"traj_n{r['n']}_d{r['d']}_s{r['seed']}.jsonl"
            events = [json.loads(line) for line in log.read_text(encoding="utf-8").splitlines()]
            tmax = max(np.diff([0.0] + [e["t"] for e in events if "max_err" in e]), default=0)
            print(" ", "seed", r["seed"], "max gap", round(tmax, 3),
                  "final max_err", r["final_max_err"])
            for e in events:
                if e["phase"] in {"graph_end", "seed", "stage_end", "restart_end", "done"}:
                    keys = ["t", "kind", "source", "phase", "why", "tau", "grad_norm", "it",
                            "rejected", "max_err", "A4_proxy", "A4", "perfect_cuts", "generations"]
                    print("   ", {k: e[k] for k in keys if k in e})
                    if r["n"] == 8 and r["d"] == 4 and e.get("kind") == "field" and e["phase"] == "graph_end":
                        check_field_seed(r["n"], r["d"], e)
    print("runner wall seconds", round(total, 2), "CPU minutes upper bound", round(total / 15, 3))


if __name__ == "__main__":
    gradient_check()
    summarize()
