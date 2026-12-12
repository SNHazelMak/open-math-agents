"""SAT encoding of the support conditions (S) for the index-2 equality branch of AME(2m, d), with an
exact lazy (CEGAR) phase stage.  Usage examples:

    python ame512_sat.py --n 6 --d 2 --mode cegar
    python ame512_sat.py --n 4 --d 2 --mode enumerate
    python ame512_sat.py --n 8 --d 4 --mode size          # size only, nothing is solved

Soundness of the symmetry breaking: the only normalisation is  x_{0...0} = 1  ("0 in C").
Per-site symbol permutations (permutation local unitaries) act transitively on words, preserve (S),
and map phase-feasible supports to phase-feasible supports, so this is WLOG.  The optional
--dmin flag is NOT WLOG: it adds the hypothesis "no two support words at Hamming distance < dmin".

Phase stage: for each support model the exact R/Z system (P) is decided in ame512_core.decide_phases.
If infeasible, a certificate y (integer, y^T A = 0, sum(y) odd) is shrunk by deletion and the clause
"not all words occurring in the certificate's equations are in C" is added.  This clause is sound:
whenever those words are in C (with (S) holding), the same blocks, hence the same equations, exist.
"""
import argparse
import json
import sys
import time
from itertools import combinations
from math import comb

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical153

import ame512_core as core


def flat_lits(n, d, T, pat_c):
    """Variables (1-based) of all words whose T^c-pattern is pat_c (T^c sorted)."""
    Tc = [i for i in range(n) if i not in T]
    out = []
    m = len(T)
    for k in range(d ** m):
        ds = [0] * n
        kk = k
        for i in T:
            ds[i] = kk % d
            kk //= d
        for i, s in zip(Tc, pat_c):
            ds[i] = s
        out.append(core.undigits(ds, d) + 1)
    return out


def encode(n, d, dmin=1, normalize=True, card=EncType.seqcounter):
    m = n // 2
    N = d ** n
    pool = IDPool(start_from=N + 1)
    clauses = []
    # (S1) exactly two words per (m-set T, pattern on T^c)
    for T in core.msets(n, m):
        for pc in range(d ** m):
            pat = core.digits(pc, m, d)
            lits = flat_lits(n, d, T, pat)
            enc = CardEnc.equals(lits=lits, bound=2, vpool=pool, encoding=card)
            clauses.extend(enc.clauses)
    # (S2) K22: rows sharing a column have identical column sets (pair variables)
    for S in core.cuts(n):
        Sc = [i for i in range(n) if i not in S]
        def word(a, c):
            ds = [0] * n
            for i, s in zip(S, core.digits(a, m, d)):
                ds[i] = s
            for i, s in zip(Sc, core.digits(c, m, d)):
                ds[i] = s
            return core.undigits(ds, d) + 1
        W = [[word(a, c) for c in range(d ** m)] for a in range(d ** m)]
        for a, a2 in combinations(range(d ** m), 2):
            P = pool.id(("P", S, a, a2))
            for c in range(d ** m):
                clauses.append([-W[a][c], -W[a2][c], P])
                clauses.append([-P, -W[a][c], W[a2][c]])
                clauses.append([-P, -W[a2][c], W[a][c]])
    # optional hypothesis: minimum distance
    if dmin > 1:
        for x in range(N):
            dx = core.digits(x, n, d)
            for k in range(1, dmin):
                for sites in combinations(range(n), k):
                    for vals in _nonzero_shifts(k, d):
                        ds = list(dx)
                        for i, v in zip(sites, vals):
                            ds[i] = (ds[i] + v) % d
                        y = core.undigits(ds, d)
                        if y > x:
                            clauses.append([-(x + 1), -(y + 1)])
    if normalize:
        clauses.append([1])
    return clauses, pool.top


def _nonzero_shifts(k, d):
    if k == 0:
        yield ()
        return
    for v in range(1, d):
        for rest in _nonzero_shifts(k - 1, d):
            yield (v,) + rest


def predicted_size(n, d, dmin=1, normalize=True, card=EncType.seqcounter):
    """Exact clause/variable counts of encode() computed without building the full instance
    (one cardinality constraint of the right size is built and multiplied)."""
    m = n // 2
    N = d ** n
    L = d ** m
    pool = IDPool(start_from=L + 1)
    one = CardEnc.equals(lits=list(range(1, L + 1)), bound=2, vpool=pool, encoding=card)
    card_aux = pool.top - L
    n_card = comb(n, m) * L
    n_cuts = comb(n, m) // 2
    pairs = comb(L, 2)
    dist_clauses = 0
    if dmin > 1:
        dist_clauses = N * sum(comb(n, k) * (d - 1) ** k for k in range(1, dmin)) // 2
    return {
        "words(vars)": N,
        "card_constraints": n_card,
        "card_aux_vars": n_card * card_aux,
        "card_clauses": n_card * len(one.clauses),
        "k22_pair_vars": n_cuts * pairs,
        "k22_clauses": n_cuts * pairs * L * 3,
        "dist_clauses": dist_clauses,
        "total_vars": N + n_card * card_aux + n_cuts * pairs,
        "total_clauses": n_card * len(one.clauses) + n_cuts * pairs * L * 3 + dist_clauses + (1 if normalize else 0),
    }


def model_support(model, N):
    return [v - 1 for v in model if 0 < v <= N]


def shrink_certificate(rows, N, eq_ids):
    """Deletion-based shrinking of an infeasible equation subset (each test is exact)."""
    keep = list(eq_ids)
    i = 0
    while i < len(keep):
        trial = keep[:i] + keep[i + 1:]
        sub = [rows[j] for j in trial]
        status, _ = core.decide_phases(sub, N)
        if status == "INFEASIBLE":
            keep = trial
        else:
            i += 1
    return keep


def cegar(n, d, dmin=1, normalize=True, max_iter=100000, log=print, time_limit=None):
    N = d ** n
    t0 = time.time()
    clauses, top = encode(n, d, dmin=dmin, normalize=normalize)
    log("instance: vars=%d clauses=%d (built in %.1fs)" % (top, len(clauses), time.time() - t0))
    s = Cadical153(bootstrap_with=clauses)
    stats = {"support_models": 0, "phase_cuts": 0, "cut_lengths": []}
    for it in range(max_iter):
        if time_limit and time.time() - t0 > time_limit:
            return "TIMEOUT", None, stats
        if not s.solve():
            return "UNSAT", None, stats
        C = model_support(s.get_model(), N)
        stats["support_models"] += 1
        ok, why, blocks = core.check_support(C, n, d)
        assert ok, "SAT model violates (S): " + why
        if dmin > 1:
            assert all(core.hamming(a, b, n, d) >= dmin for a, b in combinations(C, 2))
        rows, NN, idx = core.phase_matrix(C, blocks)
        status, res = core.decide_phases(rows, NN)
        if status == "SOLVABLE":
            return "AME_FOUND", (C, res, blocks), stats
        eq = sorted(res.keys())
        eq = shrink_certificate(rows, NN, eq)
        sub = [rows[j] for j in eq]
        st2, y = core.decide_phases(sub, NN)
        assert st2 == "INFEASIBLE" and core.verify_infeasibility_certificate(sub, NN, y)
        inv = {i: w for w, i in idx.items()}
        words = sorted({inv[k] for j in eq for k in rows[j]})
        s.add_clause([-(w + 1) for w in words])
        stats["phase_cuts"] += 1
        stats["cut_lengths"].append(len(words))
    return "ITER_LIMIT", None, stats


def enumerate_supports(n, d, normalize=False, dmin=1, limit=10 ** 7):
    N = d ** n
    clauses, _ = encode(n, d, dmin=dmin, normalize=normalize)
    s = Cadical153(bootstrap_with=clauses)
    out = []
    while s.solve():
        C = model_support(s.get_model(), N)
        out.append(tuple(sorted(C)))
        s.add_clause([-(w + 1) for w in C])
        if len(out) >= limit:
            break
    return out


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--d", type=int, required=True)
    ap.add_argument("--dmin", type=int, default=1)
    ap.add_argument("--mode", choices=["size", "cegar", "enumerate"], default="size")
    ap.add_argument("--no-normalize", action="store_true")
    ap.add_argument("--time-limit", type=float, default=None)
    a = ap.parse_args()
    if a.mode == "size":
        print(json.dumps(predicted_size(a.n, a.d, a.dmin, not a.no_normalize), indent=1))
    elif a.mode == "enumerate":
        sols = enumerate_supports(a.n, a.d, normalize=not a.no_normalize, dmin=a.dmin)
        print("supports:", len(sols))
    else:
        st, res, stats = cegar(a.n, a.d, dmin=a.dmin, normalize=not a.no_normalize, time_limit=a.time_limit)
        print("result:", st, "stats:", {k: (v if k != "cut_lengths" else sorted(set(v))) for k, v in stats.items()})
        if st == "AME_FOUND":
            C, phi, blocks = res
            psi = core.build_state(C, phi, a.n, a.d)
            print("support", len(C), "phase denominators", sorted({p.denominator for p in phi}),
                  "float sanity max cut err %.2e" % core.numeric_max_cut_error(psi, a.n, a.d))
