"""Search binary-periodic nonlinear OAs and test matched rectangles."""
import os
for v in ("MKL_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[v] = "1"
import tempfile
from collections import Counter, defaultdict
from itertools import combinations
import json
from pathlib import Path
import sys
import time
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195

OUT = Path(__file__).resolve().parent
tempfile.tempdir = str(OUT)
sys.path.insert(0, str(Path.cwd()))
from engine.core import Problem

words = np.arange(65536, dtype=np.int32)
par = np.array([i.bit_count() & 1 for i in range(65536)], dtype=np.int32)
weight = np.array([((i | i >> 1) & 0x5555).bit_count() for i in range(65536)])
masks = [sum(3 << (2*i) for i in t) for t in combinations(range(8), 4)]
sides = [words[(words & m) == words] for m in masks]
counts = Counter()
best = float("inf")
problem = Problem(8, 4)


def log(**data):
    with logfile.open("a", encoding="utf8") as f:
        print(json.dumps(dict(sec=round(time.monotonic()-start, 2), **data)), file=f)


def save(state, path):
    tmp = path.with_suffix(".tmp")
    with tmp.open("wb") as f:
        np.save(f, state)
    os.replace(tmp, path)


def score(state):
    global best
    state = state.reshape((4,)*8) / np.linalg.norm(state)
    err = float(problem.metrics(state)["max_err"])
    if err < best:
        save(state, OUT/"best_state.npy")
        best = err
        log(best=best)
    return err


def span(rows):
    a = np.array([0], np.int32)
    for r in rows:
        a = np.concatenate((a, a ^ r))
    return a


def syndrome(checks, x=words):
    a = np.zeros_like(x)
    for r in checks:
        a = (a << 1) | par[r & x]
    return a


def pairs(C, k):
    """Return required matchings, or None on any odd row intersection."""
    forced, choices = set(), set()
    for mask in masks:
        a, b = C & mask, C & ~mask
        order = np.argsort(b).reshape(-1, k)
        assert np.all(b[order] == b[order[:, :1]]) and len(np.unique(b)) == 256
        common = defaultdict(list)
        for col in order:
            for i, j in combinations(col.tolist(), 2):
                x, y = int(a[i]), int(a[j])
                if x > y:
                    x, y, i, j = y, x, j, i
                common[x, y].append((i, j))
        for edges in common.values():
            if len(edges) % 2:
                return None
            def rect(p, q):
                (x, y), (u, v) = edges[p], edges[q]
                return tuple(sorted((tuple(sorted((x, v))), tuple(sorted((y, u))))))
            if len(edges) == 2:
                forced.add(rect(0, 1))
            else:
                choices.add(tuple(tuple(sorted((rect(0, x), rect(y, z))))
                                  for x, y, z in [(1, 2, 3), (2, 1, 3), (3, 1, 2)]))
    return forced, choices


def solve(rows, bits, deadline=float("inf")):
    """Eliminate mod 2^bits; strongest equations first, divide out common twos."""
    q = 1 << bits
    todo = defaultdict(list)
    for (a, b), (c, d) in rows:
        todo[bits].append(({a: 1, b: 1, c: -1, d: -1}, q//2))
    pivots = {}
    order = {}
    while todo:
        t = max(todo)
        pending = todo.pop(t)
        mod = 1 << t
        while pending:
            if time.monotonic() > deadline:
                raise TimeoutError
            row, rhs = pending.pop()
            while row:
                p = min((i for i in row if i in pivots), key=order.get, default=None)
                if p is None:
                    p = next((i for i, x in row.items() if x & 1), None)
                if p is None:
                    if rhs & 1:
                        return None
                    todo[t-1].append(({i: x//2 for i, x in row.items()}, rhs//2))
                    break
                if p not in pivots:
                    r = pow(row.pop(p), -1, mod)
                    order[p] = len(order)
                    pivots[p] = (mod, {i: x*r % mod for i, x in row.items()}, rhs*r % mod)
                    break
                _, other, val = pivots[p]
                r = row.pop(p)
                rhs = (rhs-r*val) % mod
                for i, x in other.items():
                    v = (row.get(i, 0)-r*x) % mod
                    if v:
                        row[i] = v
                    else:
                        row.pop(i, None)
            else:
                if rhs:
                    return None
    result = defaultdict(int)
    for p, (mod, row, rhs) in reversed(list(pivots.items())):
        result[p] = (rhs-sum(x*result[i] for i, x in row.items())) % mod
    assert all((result[a]+result[b]-result[c]-result[d]) % q == q//2
               for (a, b), (c, d) in rows)
    return result


def rooted(forced, choices, root):
    def variable(rect):
        if rect not in ids:
            ids[rect] = len(ids)+1
        return ids[rect]
    ids = {}
    with Cadical195() as s:
        for rect in forced:
            if root in rect[0] or root in rect[1]:
                s.add_clause([variable(rect)])
        for options in choices:
            faces = [variable(r) for m in options for r in m if root in r[0] or root in r[1]]
            if faces:
                assert len(faces) == 3
                # No auxiliaries: face IDs are allocated lazily.
                s.add_clause([-v for v in faces])
                for a, b in combinations(faces, 2):
                    s.add_clause([a, b])
        return s.solve()


def phases(C, k, forced, choices):
    if any(not rooted(forced, choices, i) for i in range(len(C))):
        counts[f"k{k}_root_unsat"] += 1
        return "root_unsat"
    stack = [(forced, list(choices))]
    deadline = end
    for _ in range(1600):
        if not stack:
            counts[f"k{k}_phase_unsat"] += 1
            return "phase_unsat"
        rows, remaining = stack.pop()
        for bits in (1, 2, 3, 4, len(C)+1):
            result = solve(sorted(rows, reverse=True), bits, deadline)
            if result is not None:
                break
        if result is None:
            continue
        q = 1 << bits
        def ok(rect):
            (a, b), (c, d) = rect
            return (result[a]+result[b]-result[c]-result[d]) % q == q//2
        bad = next((c for c in remaining if not any(all(map(ok, m)) for m in c)), None)
        if bad is not None:
            left = [c for c in remaining if c != bad]
            stack.extend((rows.union(m), left) for m in bad)
            continue
        labels = [result[i] for i in range(len(C))]
        state = np.zeros(65536, complex)
        state[C] = np.exp(2j*np.pi*np.array([x/q for x in labels])) / np.sqrt(len(C))
        err = score(state)
        log(exact_match=True, max_err=err)
        if err < 1e-12:
            tag = "HIT-" + str(time.time_ns())
            save(state.reshape((4,)*8), OUT/(tag+".npy"))
            (OUT/(tag+".json")).write_text(json.dumps(dict(C=C.tolist(), k=k, n=bits-1, modulus=q,
                                                labels=labels, max_err=err)))
            raise SystemExit(0)
        return "metrics_failed"
    if stack:
        counts[f"k{k}_phase_budget"] += 1
        return "phase_budget"
    else:
        counts[f"k{k}_phase_unsat"] += 1
        return "phase_unsat"


