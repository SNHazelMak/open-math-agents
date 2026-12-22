"""Search binary-periodic nonlinear OAs and test matched rectangles."""
import os
for v in ("MKL_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[v] = "6"
import tempfile
import gzip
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
from strategies.r6s2 import CodeStream, support_from_conf
from engine.core import Problem
import six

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
    if any(not rooted(forced, choices, i) for i in range(min(8, len(C)))):
        counts[f"k{k}_root_unsat"] += 1
        return
    stack = [(forced, list(choices))]
    deadline = min(end, time.monotonic()+45)
    for _ in range(1600):
        if not stack:
            counts[f"k{k}_phase_unsat"] += 1
            return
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
            (OUT/(tag+".json")).write_text(json.dumps(dict(C=C.tolist(), k=k, n=bits-1,
                                                labels=labels, max_err=err)))
            raise SystemExit(0)
        return
    if stack:
        counts[f"k{k}_phase_budget"] += 1
    else:
        counts[f"k{k}_phase_unsat"] += 1


def test(C, k, source):
    counts[f"k{k}_{source}_nonlinear"] += 1
    equations = pairs(C, k)
    if equations is None:
        counts[f"k{k}_odd"] += 1
    else:
        if counts["even"] < 3 or source != "plane":
            log(even_support=C.tolist(), forced=len(equations[0]), choices=len(equations[1]))
        counts["even"] += 1
        try:
            phases(C, k, *equations)
        except TimeoutError:
            counts[f"k{k}_phase_budget"] += 1
    log(source=source, counts=counts)


def nonlinear_slices(B):
    """For each hyperplane A<B find all high-weight cosets of A and affine planes."""
    base = span(B)
    T = words[:64]
    signs = 1 - 2*par[T[:, None] & T]
    reps = words[::64]
    low = (weight[reps[:, None] ^ base] < 5).astype(np.float64)
    totals = low.sum(1)
    coeff = low @ signs
    tested = 0
    for z in range(1, 64):
        counts["hyperplanes"] += 1
        odd = int(base[z & -z])
        G = set(reps[totals == -coeff[:, z]].tolist())
        G.update((reps[totals == coeff[:, z]] ^ odd).tolist())
        # Representatives use the first six bits to distinguish the two halves.
        assert odd in G and 0 not in G
        if len(G) < 4:
            continue
        index = (z & -z).bit_length()-1
        A = [b ^ (odd if z >> i & 1 else 0) for i, b in enumerate(B) if i != index]
        for x, y in combinations(sorted(G-{odd}), 2):
            u = x ^ y ^ odd
            if u <= y or u not in G:
                continue
            W = words[syndrome(A) == 0]
            C = W[(par[W & odd] + par[W & x] + par[W & y]) < 2]
            assert len(C) == 1024
            test(C, 4, "plane")
            tested += 1
            if tested >= 24 or time.monotonic() >= end:
                return


def switches(A, rng):
    """Switch between two codimension-two sections with a common selector."""
    code = span(A)
    piv = {int(x).bit_length()-1 for x in code[1:]}
    reps = words[(words & sum(1 << i for i in piv)) == 0]
    good = (weight[reps[:, None] ^ code] >= 5).all(axis=1)
    v = np.flatnonzero(good)
    i, j = np.nonzero(np.triu(good[v[:, None] ^ v], 1))
    x, y = v[i], v[j]
    keep = y < (x ^ y)
    triples = np.column_stack((x[keep], y[keep], x[keep] ^ y[keep]))
    if not len(triples):
        return
    # A selector outside either plane shifts all three characters into good cosets.
    pool = defaultdict(list)
    order = rng.permutation(len(triples))[:512]
    for a,b,c in triples[order]:
        selectors = (v ^ a)[good[v ^ a ^ b] & good[v ^ a ^ c]]
        for z in selectors.tolist():
            if z:
                pool[z].append((int(a),int(b),int(c)))
    tried = 0
    W = words[syndrome(A) == 0]
    for z, planes in pool.items():
        for t, u in combinations(planes, 2):
            if any((p ^ q) in (0, z) for p in t for q in u):
                continue
            a,b,c,d,h = (int(reps[i]) for i in (*t[:2], *u[:2], z))
            choose = par[W & h] != 0
            C = W[np.where(choose, (par[W & a] | par[W & b]) == 0,
                           (par[W & c] | par[W & d]) == 0)]
            assert len(C) == 1024
            log(switch=A+[a,b,c,d,h])
            test(C, 4, "switch")
            tried += 1
            if tried >= 6 or time.monotonic() >= end:
                return


def sat(checks, k, replay=None):
    """Variables are cosets of ker(checks); a translated solution contains zero."""
    counts[f"k{k}_sat_calls"] += 1
    n = 1 << len(checks)
    ids = words[:n]
    syn = syndrome(checks)
    constraints = {}
    for side in sides:
        sub = np.unique(syn[side])
        mult = 256 // len(sub)
        if k % mult:
            counts[f"k{k}_rank_reject"] += 1
            log(k=k, checks=checks, outcome="rank_reject", mult=mult)
            return
        constraints[tuple(sub.tolist())] = k//mult
    log(encoding=k, checks=checks, partitions=len(constraints))
    proof = replay is None and k == 2 and counts["proofs"] < 16
    with Cadical195(with_proof=proof) as s:
        def add(clauses):
            if replay is None:
                s.append_formula(clauses)
            else:
                replay.extend(clauses)
        add([[1]])
        if k == 2:
            # At the translated root, distances 1 and 2 are impossible.
            forbidden = np.unique(syn[(weight > 0) & (weight <= 2)])
            add([[-x-1] for x in forbidden.tolist()])
        top = n
        for partition, (group, limit) in enumerate(constraints.items()):
            if time.monotonic() >= end:
                return
            seen = np.zeros(n, bool)
            group = np.array(group)
            for x in range(n):
                if not seen[x]:
                    inds = group ^ x
                    seen[inds] = True
                    lits = (inds+1).tolist()
                    # Each partition has the same total quota, so one exact
                    # partition and upper bounds on the rest suffice.
                    encode = CardEnc.atmost if partition else CardEnc.equals
                    cnf = encode(lits=lits, bound=limit, top_id=top,
                                 encoding=EncType.seqcounter)
                    top = max(top, cnf.nv)
                    add(cnf.clauses)
        log(encoded=k, variables=top)
        if replay is not None:
            return
        outcome = "model_limit"
        for attempt in range(48):
            if time.monotonic() >= end:
                counts[f"k{k}_budget"] += 1
                outcome = "deadline"
                break
            s.conf_budget(10000 if k == 4 else 5000)
            result = s.solve_limited()
            if result is not True:
                outcome = "exhausted" if result is False else "budget"
                counts[f"k{k}_"+outcome] += 1
                if proof and not attempt and result is False:
                    lines = s.get_proof()
                    if lines:
                        name = f"proof-{time.time_ns()}.drat.gz"
                        with gzip.open(OUT/name, "wt", encoding="ascii") as f:
                            for line in lines:
                                print(line,file=f)
                        log(proof=name, checks=checks, k=k, lines=len(lines))
                        counts["proofs"] += 1
                break
            model = np.array(s.get_model()[:n]) > 0
            pos = ids[model]
            assert len(pos)*65536 == 256*k*n
            if np.all(model[pos[:, None] ^ pos]):
                counts[f"k{k}_linear_skipped"] += 1
            else:
                test(words[model[syn]], k, "sat")
            # Every translate has the same labelled-phase feasibility.
            for block in {tuple(sorted((pos ^ x).tolist())) for x in pos}:
                s.add_clause([-i-1 for i in block])
        else:
            counts[f"k{k}_model_limit"] += 1
        counts.update({f"k{k}_{key}": val for key, val in s.accum_stats().items()})
        log(k=k, checks=checks, outcome=outcome, stats=s.accum_stats(), counts=counts)


def replay_proof(checks):
    """Write the original DIMACS for an initial UNSAT record, without solving."""
    global logfile, start, end
    from pysat.formula import CNF
    logfile = OUT/"replay.jsonl"
    start, end = time.monotonic(), float("inf")
    cnf = CNF()
    sat(checks, 2, replay=cnf)
    cnf.to_file(str(OUT/"replay.cnf"))


def run(seed, threshold, stop):
    global logfile, start, end, best
    start = time.monotonic()
    end = stop
    logfile = OUT/"progress.jsonl"
    best = threshold
    counts.clear()
    log(seed=seed, k1="shortening: 18 > 15")
    score(np.load("evo/best_state.npy", allow_pickle=False))
    shared = OUT.parent/"shared_best.npy"
    if shared.exists():
        score(np.load(shared, allow_pickle=False))
    assert solve([((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))], 1)
    rng = np.random.default_rng(seed)
    for A, clique in six.classify(span, weight, words, log):
        if time.monotonic() >= end:
            log(six_incomplete=True, counts=counts)
            return
        if clique is None:
            continue
        checks = A.copy()
        for x in clique:
            if x not in span(checks):
                checks.append(x)
        if len(checks) == 10:
            sat(checks, 2)
    if time.monotonic() >= end:
        return
    stream = CodeStream(8, 4, 2, 2)
    while time.monotonic() < end:
        conf = stream.dive(rng)
        if not conf:
            continue
        gen = support_from_conf(stream.geo, conf, 8, 4)[0]
        B = (gen @ (1 << np.arange(16))).tolist()
        assert len(set((span(B) & 63).tolist())) == 64
        counts["frames"] += 1
        log(frame=counts["frames"], B=B)
        basis = []
        for x in rng.permutation(span(B)[1:]).tolist():
            if x not in span(basis):
                basis.append(x)
                if len(basis) == 4:
                    break
        switches(basis, rng)
        if time.monotonic() < end:
            nonlinear_slices(B)
        for k in (2, 4):
            if time.monotonic() >= end:
                break
            d = int(rng.choice([11, 11, 12] if k == 2 else [8, 9, 10]))
            checks = B.copy()
            while len(checks) < d:
                x = int(rng.integers(65536))
                if x not in span(checks):
                    checks.append(x)
            sat(checks, k)
    log(done=True, counts=counts)
