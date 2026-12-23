"""Rooted local feasibility probe at multiplicity k = 3 (L4, prover claudeopus55, round 1).

Model (all constraints are NECESSARY for a k = 3 H1 support translated so that the root word 0 is in C):
  variables  X_y for every word y in Q^8 (Q = {0,1,2,3}) of weight wt(y) <= R (weight = number of nonzero sites);
  root       X_0;
  balance    for every 4-set U of sites and every a in Q^U with wt(a) <= R - 4, exactly 3 of the 16 words
             (a on U, anything on the complement) are in C -- all 16 have weight <= R, so the constraint is complete;
  distance   no two words of C at Hamming distance 1 or 2 (Lemma 1, k = 3).
No cut-graph, transport or phase constraint is encoded: only root, balance and distance.

A SAT answer means only that this rooted relaxation is consistent: it is NOT evidence for H1.
An UNSAT answer would be computer-assisted exact evidence against k = 3 only after an independent certificate check.

Usage: python rooted_sat_claudeopus55_r1.py R [solver]
"""
import sys, itertools, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

R = int(sys.argv[1]) if len(sys.argv) > 1 else 5
SOLVER = sys.argv[2] if len(sys.argv) > 2 else 'cadical195'
n, q = 8, 4

pool = IDPool()
words = []
for supp_size in range(R + 1):
    for supp in itertools.combinations(range(n), supp_size):
        for letters in itertools.product(range(1, q), repeat=supp_size):
            y = [0] * n
            for s, c in zip(supp, letters):
                y[s] = c
            words.append(tuple(y))
var = {y: pool.id(('x', y)) for y in words}
clauses = [[var[(0,) * n]]]

nbal = 0
for U in itertools.combinations(range(n), 4):
    comp = [s for s in range(n) if s not in U]
    for a in itertools.product(range(q), repeat=4):
        if sum(1 for c in a if c) > R - 4:
            continue
        lits = []
        for b in itertools.product(range(q), repeat=4):
            y = [0] * n
            for s, c in zip(U, a):
                y[s] = c
            for s, c in zip(comp, b):
                y[s] = c
            lits.append(var[tuple(y)])
        enc = CardEnc.equals(lits=lits, bound=3, vpool=pool, encoding=EncType.seqcounter)
        clauses.extend(enc.clauses)
        nbal += 1

ndist = 0
for y in words:
    vy = var[y]
    # neighbours at distance 1 and 2 with larger index only (avoid duplicates)
    for d in (1, 2):
        for S in itertools.combinations(range(n), d):
            for repl in itertools.product(range(q), repeat=d):
                if any(repl[j] == y[S[j]] for j in range(d)):
                    continue
                z = list(y)
                for s, c in zip(S, repl):
                    z[s] = c
                z = tuple(z)
                if z in var and var[z] > vy:
                    clauses.append([-vy, -var[z]])
                    ndist += 1

print(f"R={R} words={len(words)} balance_constraints={nbal} distance_clauses={ndist} total_clauses={len(clauses)} vars={pool.top}")
t = time.time()
with Solver(name=SOLVER, bootstrap_with=clauses) as s:
    res = s.solve()
    print("result:", "SAT" if res else "UNSAT", f"time={time.time()-t:.1f}s")
    if res:
        model = set(l for l in s.get_model() if l > 0)
        C = [y for y in words if var[y] in model]
        from collections import Counter
        wd = Counter(sum(1 for c in y if c) for y in C)
        print("weight distribution of chosen words (relative to root):", dict(sorted(wd.items())))
        import numpy as np
        np.save(f'rooted_model_R{R}_claudeopus55_r1.npy', np.array(C, dtype=np.int8))
        print(f'saved rooted_model_R{R}_claudeopus55_r1.npy; verify with verify_rooted_claudeopus55_r1.py')
