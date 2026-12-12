"""Lazy-rectangle variant of the (S) encoding (draft_2, section 4.2).

Base instance: only the exact fibre constraints (exactly two words per m-set T and pattern on T^c),
plus the WLOG unit clause x_0 = 1 and, if requested, the --dmin HYPOTHESIS clauses.  No K22 pair
variables are built.  K22 is enforced lazily: for a model C and a cut {S, S^c}, take x in C, its row
partner y (same S-pattern), its column partner z (same S^c-pattern) and the fourth corner w
(S-pattern of z, S^c-pattern of y).  If w is not in C, add the clause

        (not x) or (not y) or (not z) or w .

Soundness: in any C satisfying (S), the rows and columns through x have exactly two words, so y and
z are the partners of x and the K22 block of x contains w; the clause holds.  Completeness of the
loop: with the fibre constraints every row and column has degree two, so the support graph of a cut
is a disjoint union of even cycles; on a cycle of length >= 6 the fourth corner above is absent,
so every model violating K22 yields at least one new clause.  Hence on termination the solver
returns exactly the supports satisfying (S) (or UNSAT), as the eager encoding does.  As in
ame512_sat, an UNSAT return is an uncertified solver result.

Usage:
    python ame512_lazy.py --n 6 --d 2 --mode enumerate
    python ame512_lazy.py --n 4 --d 2 --mode cegar
    python ame512_lazy.py --n 8 --d 4 --mode size      # counts only, nothing is built or solved
"""
import argparse
import json
import time
from itertools import combinations
from math import comb

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical153

import ame512_core as core
import ame512_sat as sat


def base_clauses(n, d, dmin=1, normalize=True, card=EncType.seqcounter):
    """Clauses and top variable of the fibre-only base instance (same variable numbering as ame512_sat)."""
    m = n // 2
    pool = IDPool(start_from=d ** n + 1)
    out = []
    for T in core.msets(n, m):
        for pc in range(d ** m):
            lits = sat.flat_lits(n, d, T, core.digits(pc, m, d))
            out.extend(CardEnc.equals(lits=lits, bound=2, vpool=pool, encoding=card).clauses)
    if dmin > 1:
        for x in range(d ** n):
            dx = core.digits(x, n, d)
            for k in range(1, dmin):
                for sites in combinations(range(n), k):
                    for vals in sat._nonzero_shifts(k, d):
                        ds = list(dx)
                        for i, v in zip(sites, vals):
                            ds[i] = (ds[i] + v) % d
                        y = core.undigits(ds, d)
                        if y > x:
                            out.append([-(x + 1), -(y + 1)])
    if normalize:
        out.append([1])
    return out, pool.top


def predicted_base_size(n, d, dmin=1, normalize=True, card=EncType.seqcounter):
    full = sat.predicted_size(n, d, dmin=dmin, normalize=normalize, card=card)
    return {
        "vars": full["total_vars"] - full["k22_pair_vars"],
        "clauses": full["total_clauses"] - full["k22_clauses"],
        "fibre_clauses": full["card_clauses"],
        "dist_clauses": full["dist_clauses"],
        "lazy_clause_length": 4,
    }


def rectangle_violations(C, n, d):
    """All (x, y, z, w) on all cuts with x, y, z in C and the fourth corner w not in C.
    Assumes every row and column of every cut has exactly two words (fibre constraints)."""
    m = n // 2
    Cs = set(C)
    D = {w: core.digits(w, n, d) for w in C}
    out = []
    for S in core.cuts(n):
        Sc = tuple(i for i in range(n) if i not in S)
        rows, cols = {}, {}
        for w in C:
            rows.setdefault(core.pattern(D[w], S), []).append(w)
            cols.setdefault(core.pattern(D[w], Sc), []).append(w)
        for x in C:
            r = rows[core.pattern(D[x], S)]
            c = cols[core.pattern(D[x], Sc)]
            assert len(r) == 2 and len(c) == 2
            y = r[0] if r[1] == x else r[1]
            z = c[0] if c[1] == x else c[1]
            w = core.undigits([D[z][i] if i in S else D[y][i] for i in range(n)], d)
            if w not in Cs:
                out.append((x, y, z, w))
    return out


class LazySupportSolver:
    def __init__(self, n, d, dmin=1, normalize=True, log=None):
        self.n, self.d, self.dmin = n, d, dmin
        clauses, self.top = base_clauses(n, d, dmin=dmin, normalize=normalize)
        self.base_size = (self.top, len(clauses))
        self.s = Cadical153(bootstrap_with=clauses)
        del clauses
        self.stats = {"rect_rounds": 0, "rect_clauses": 0}
        self.log = log

    def next_support(self, deadline=None):
        """Return the next C satisfying (S) (and the added blocking clauses), or None if UNSAT,
        or 'TIMEOUT'."""
        N = self.d ** self.n
        while True:
            if deadline and time.time() > deadline:
                return "TIMEOUT"
            if not self.s.solve():
                return None
            C = sat.model_support(self.s.get_model(), N)
            viol = rectangle_violations(C, self.n, self.d)
            if not viol:
                ok, why, _ = core.check_support(C, self.n, self.d, want_blocks=False)
                assert ok, why
                return C
            self.stats["rect_rounds"] += 1
            for (x, y, z, w) in set(viol):
                self.s.add_clause([-(x + 1), -(y + 1), -(z + 1), w + 1])
                self.stats["rect_clauses"] += 1

    def block(self, words):
        self.s.add_clause([-(w + 1) for w in words])


def enumerate_supports(n, d, normalize=False, dmin=1, limit=10 ** 7):
    L = LazySupportSolver(n, d, dmin=dmin, normalize=normalize)
    out = []
    while len(out) < limit:
        C = L.next_support()
        if C is None:
            break
        out.append(tuple(sorted(C)))
        L.block(C)
    return out, L.stats


def cegar(n, d, dmin=1, normalize=True, time_limit=None, log=print):
    t0 = time.time()
    L = LazySupportSolver(n, d, dmin=dmin, normalize=normalize)
    log("base instance: vars=%d clauses=%d (built in %.1fs)" % (L.base_size + (time.time() - t0,)))
    stats = {"support_models": 0, "phase_cuts": 0, "cut_lengths": []}
    deadline = t0 + time_limit if time_limit else None
    while True:
        C = L.next_support(deadline)
        if C == "TIMEOUT":
            return "TIMEOUT", None, {**stats, **L.stats}
        if C is None:
            return "UNSAT", None, {**stats, **L.stats}
        stats["support_models"] += 1
        ok, why, blocks = core.check_support(C, n, d)
        assert ok, why
        rows, NN, idx = core.phase_matrix(C, blocks)
        status, res = core.decide_phases(rows, NN)
        if status == "SOLVABLE":
            assert core.verify_phase_solution(rows, res)[0]
            return "AME_FOUND", (C, res, blocks), {**stats, **L.stats}
        eq = sat.shrink_certificate(rows, NN, sorted(res.keys()))
        sub = [rows[j] for j in eq]
        st2, y = core.decide_phases(sub, NN)
        assert st2 == "INFEASIBLE" and core.verify_infeasibility_certificate(sub, NN, y)
        inv = {i: w for w, i in idx.items()}
        words = sorted({inv[k] for j in eq for k in rows[j]})
        L.block(words)
        stats["phase_cuts"] += 1
        stats["cut_lengths"].append(len(words))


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
        print(json.dumps(predicted_base_size(a.n, a.d, a.dmin, not a.no_normalize), indent=1))
    elif a.mode == "enumerate":
        sols, st = enumerate_supports(a.n, a.d, normalize=not a.no_normalize, dmin=a.dmin)
        print("supports:", len(sols), st)
    else:
        st, res, stats = cegar(a.n, a.d, dmin=a.dmin, normalize=not a.no_normalize, time_limit=a.time_limit)
        print("result:", st, "stats:", {k: (v if k != "cut_lengths" else sorted(set(v))) for k, v in stats.items()})
