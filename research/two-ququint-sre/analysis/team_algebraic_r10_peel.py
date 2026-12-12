"""Eliminate Macaulay columns forced to zero by off-diagonal rows."""

import argparse
from collections import Counter, defaultdict, deque
from fractions import Fraction
from math import lcm
from time import process_time

from .team_algebraic_r10_screen import (
    col, coefficient_row, exact_dual, matched_rows, modular_dependencies, norm_coeff,
    offdiagonal_rows,
)


class ZeroPeel:
    def __init__(self):
        self.ids = {}
        self.rows = []
        self.monomials = []
        self.degree = []
        self.adjacent = defaultdict(list)
        self.pivots = {}
        self.order = []
        self.transpose = {}

    def column_id(self, key):
        if key in self.transpose:
            return self.transpose[key]
        (d, e), a, b = key
        flipped = col(e, d, b, a)
        c = self.ids.setdefault(min(key, flipped), len(self.ids))
        self.transpose[key] = self.transpose[flipped] = c
        return c

    def row(self, monomial):
        row = Counter()
        for k, c in coefficient_row(*monomial).items():
            row[self.column_id(k)] += c
        return {k: c for k, c in row.items() if c}

    def add(self, monomial):
        row = self.row(monomial)
        active = [k for k in row if k not in self.pivots]
        if not active:
            return
        i = len(self.rows)
        self.rows.append(row)
        self.monomials.append(monomial)
        self.degree.append(len(active))
        queue = deque([i] if len(active) == 1 else [])
        for k in active:
            self.adjacent[k].append(i)
        while queue:
            j = queue.popleft()
            if self.degree[j] != 1:
                continue
            c, = (k for k in self.rows[j] if k not in self.pivots)
            self.pivots[c] = j
            self.order.append(c)
            for w in self.adjacent.pop(c):
                self.degree[w] -= 1
                if self.degree[w] == 1:
                    queue.append(w)

    def certificate(self, monomial):
        raw = self.row(monomial)
        if not self.pivots.keys() >= raw.keys():
            return None
        coeff = {k: Fraction(v) for k, v in raw.items()}
        combination = [(monomial, Fraction(1))]
        for k in reversed(self.order):
            if not coeff.get(k):
                continue
            j = self.pivots[k]
            row = self.rows[j]
            f = -coeff[k] / row[k]
            combination.append((self.monomials[j], f))
            for c, v in row.items():
                coeff[c] = coeff.get(c, 0) + v*f
        assert not any(coeff.values())
        check = Counter()
        for m, v in combination:
            for c, a in self.row(m).items():
                check[c] += a*v
        rhs = sum(v*norm_coeff(*m) for m, v in combination)
        assert not any(check.values()) and rhs != 0
        return rhs, combination


def reduce_fraction(row, substitutions):
    row = dict(row)
    used = {}
    for c, (d, a) in substitutions.items():
        f = row.pop(c, 0)
        if f:
            used[c] = f
            if d is not None:
                row[d] = row.get(d, 0) + f*a
    return {c: v for c, v in row.items() if v}, used


def two_term(engine, matched, start, limit):
    substitutions = {c: (None, 0) for c in engine.order}
    sources = {c: (engine.pivots[c], engine.rows[engine.pivots[c]][c])
               for c in engine.order}
    rows = []
    source_indices = []
    seen = defaultdict(list)
    for i, raw in enumerate(engine.rows):
        row = {k: c for k, c in raw.items() if k not in substitutions}
        key = hash(frozenset(row.items()))
        if not row or any(row == rows[j] for j in seen[key]):
            continue
        seen[key].append(len(rows))
        rows.append(row)
        source_indices.append(i)
    del seen
    adjacent = defaultdict(set)
    for i, row in enumerate(rows):
        for c in row:
            adjacent[c].add(i)
    queue = deque(i for i, row in enumerate(rows) if 0 < len(row) <= 2)
    while queue:
        i = queue.popleft()
        row = rows[i]
        if not 0 < len(row) <= 2:
            continue
        c = min(row, key=lambda k: (len(adjacent[k]), k))
        d = next((k for k in row if k != c), None)
        a = -Fraction(row[d]) / row[c] if d is not None else 0
        sources[c] = source_indices[i], row[c]
        substitutions[c] = (d, a)
        for j in adjacent.pop(c):
            entry = rows[j]
            term = entry.pop(c)
            if d is not None:
                value = entry.get(d, 0) + term*a
                if value:
                    entry[d] = value
                    adjacent[d].add(j)
                elif d in entry:
                    del entry[d]
                    adjacent[d].remove(j)
            if len(entry) <= 2:
                queue.append(j)
        if len(substitutions) % 100 == 0 and process_time()-start >= limit:
            print("stopped two-term peeling at CPU limit", flush=True)
            return
    print("exact singleton and two-term substitutions:", len(substitutions),
          "free column variables:", len(engine.ids)-len(substitutions), flush=True)
    main_rows = [engine.row(m) for m in matched]
    target = [norm_coeff(*m) for m in matched]
    forms = [reduce_fraction(row, substitutions)[0] for row in main_rows]
    scales = [lcm(*(Fraction(v).denominator for v in row.values())) for row in forms]
    integer_rows = [{c: int(v*scale) for c, v in row.items()} for row, scale in zip(forms, scales)]
    integer_target = [v*scale for v, scale in zip(target, scales)]
    for p in (1009, 1013):
        rank, columns, dep, _ = modular_dependencies(integer_rows, p, integer_target)
        print(f"mod {p} matched rows after two-term peeling: {len(matched)} x {columns}; "
              f"pivot count {rank}; separating row dependency {None if dep is None else len(dep)}",
              flush=True)
        if dep is None:
            continue
        exact = exact_dual(integer_rows, integer_target, sorted(dep))
        if exact is None:
            continue
        combination = {matched[i]: w*scales[i] for i, w in exact[0].items()}
        lifted = Counter()
        for i, w in exact[0].items():
            for c, v in reduce_fraction(main_rows[i], substitutions)[1].items():
                lifted[c] -= w*scales[i]*v
        items = list(substitutions.items())
        for pos in reversed(range(len(items))):
            c, (d, a) = items[pos]
            if not lifted[c]:
                continue
            i, diag = sources[c]
            f = Fraction(lifted[c]) / diag
            combination[engine.monomials[i]] = combination.get(engine.monomials[i], 0) + f
            reduced, earlier = reduce_fraction(engine.rows[i], dict(items[:pos]))
            want = {c: diag}
            if d is not None:
                want[d] = -a*diag
            assert reduced == want
            for k, v in earlier.items():
                lifted[k] -= f*v
        check = Counter()
        for m, w in combination.items():
            for c, v in engine.row(m).items():
                check[c] += w*v
        rhs = sum(w*norm_coeff(*m) for m, w in combination.items())
        assert not any(check.values()) and rhs != 0
        print("exact separating coefficient functional:", sum(bool(v) for v in combination.values()),
              "terms; value on N^7:", rhs, flush=True)
        for m, v in combination.items():
            if v:
                print(m, v)
        return
    print("two-term peeling and matched rank screens did not separate", flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("layers", nargs="+", type=int, choices=range(3, 8))
    parser.add_argument("--cpu-limit", type=int, default=900)
    parser.add_argument("--two-term", action="store_true")
    args = parser.parse_args()
    start = process_time()
    engine = ZeroPeel()
    matched = tuple(matched_rows())
    count = 0
    for k in args.layers:
        print("begin unmatched layer", k, flush=True)
        for i, m in enumerate(offdiagonal_rows(k), 1):
            engine.add(m)
            count += 1
            if count % 5000 == 0:
                print(f"constructed {count}; {len(engine.ids)} columns encountered; "
                      f"{len(engine.pivots)} forced zero; CPU {process_time()-start:.1f}s",
                      flush=True)
            if count % 100 == 0 and process_time()-start >= args.cpu_limit:
                print("stopped at CPU limit without consuming all requested rows", flush=True)
                return
        print(f"finished layer {k}: {i} rows", flush=True)
        residual = [len(engine.row(m).keys() - engine.pivots.keys()) for m in matched]
        print("columns forced zero:", len(engine.pivots),
              "minimum active columns on a matched row:", min(residual), flush=True)
        if 0 in residual:
            rhs, terms = engine.certificate(matched[residual.index(0)])
            print("exact separating coefficient functional:", len(terms),
                  "terms; value on N^7:", rhs, flush=True)
            for m, v in terms:
                print(m, v)
            return
    print("singleton column peeling did not separate", flush=True)
    if args.two_term:
        two_term(engine, matched, start, args.cpu_limit)


if __name__ == "__main__":
    main()
