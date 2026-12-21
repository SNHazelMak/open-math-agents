"""Necessary period-two support constraints for a literal-sector 512-word AME."""
from itertools import combinations, product, permutations
from collections import defaultdict, Counter

from pysat.solvers import Solver


def build():
    words = [w for w in product(range(4), repeat=4) if sum(a >> 1 for a in w) % 2]
    var = {w: i for i, w in enumerate(words, 1)}
    clauses = []
    def row_constraints(g, required=False):
        vs = [var[w] for w in g]
        clauses.extend([-a, -b, -c] for a, b, c in combinations(vs, 3))
        clauses.extend([-a] + [b for b in vs if b != a] for a in vs)
        if required:
            clauses.append(vs)
    for w in words:
        clauses.append([-var[w], var[w[1], w[0], w[3], w[2]]])
    for w, v in combinations(words, 2):
        if sum(a != b for a, b in zip(w, v)) == 1:
            clauses.append([-var[w], -var[v]])
    for i, j in combinations(range(4), 2):
        k, l = [s for s in range(4) if s not in (i, j)]
        by_row = defaultdict(list)
        at = {}
        for w in words:
            row, col = (w[i], w[j]), (w[k], w[l])
            by_row[row].append(w)
            at[row, col] = var[w]
        for row, g in by_row.items():
            row_constraints(g, (i, j) in [(0, 1), (2, 3)] and row[0] == row[1])
        if i != 0:
            continue
        for row, row2 in combinations(by_row, 2):
            common = [col for col in product(range(4), repeat=2)
                      if (row, col) in at and (row2, col) in at]
            for c, d in combinations(common, 2):
                square = [at[t, u] for t in (row, row2) for u in (c, d)]
                for a in square:
                    clauses.append([a] + [-b for b in square if b != a])
    for h in product(range(2), repeat=4):
        fiber = [w for w in words if tuple(a >> 1 for a in w) == h]
        for i in range(4):
            for b in range(2):
                vs = [var[w] for w in fiber if w[i] % 2 == b]
                clauses.extend([-a, -b, -c] for a, b, c in combinations(vs, 3))
    return var, clauses


def orbit(subject):
    perms = [p for p in permutations(range(4)) if (p[0] >> 1) == (p[1] >> 1)]
    copies = set()
    for p, q, flip, alt, ex in product(perms, perms, range(2), range(2), range(2)):
        ws = []
        for u, v, w, z in subject:
            a,b,c,d = p[u],p[v],q[w],q[z]
            if flip: a,b = b,a
            if alt: c,d = d,c
            if ex: a,b,c,d = c,d,a,b
            ws.append((a,b,c,d))
        copies.add(tuple(sorted(ws)))
    return copies


def census():
    var, clauses = build()
    words = sorted(var)
    print("Variables", len(var), "clauses", len(clauses))
    reps = []
    with Solver(name='g4', bootstrap_with=clauses) as solver:
        while solver.solve():
            pos = {z for z in solver.get_model() if z > 0}
            witness = [w for w in words if var[w] in pos]
            assert all(any((abs(z) in pos) == (z > 0) for z in c) for c in clauses)
            copies = orbit(witness)
            for copy in copies:
                used = set(copy)
                solver.add_clause([-var[w] if w in used else var[w] for w in words])
            reps.append((min(copies), len(copies)))
    counts = Counter((len(x), n) for x, n in reps)
    print("Census (size, orbit cardinality):", sorted(counts.items()))
    for x,n in sorted(reps):
        print("Type",len(x),n,":"," ".join("".join(map(str,w)) for w in x))
    return reps


if __name__ == '__main__':
    census()
