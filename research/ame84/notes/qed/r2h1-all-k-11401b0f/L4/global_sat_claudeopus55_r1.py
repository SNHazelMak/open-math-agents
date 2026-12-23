"""Global probe: does a four-balanced C in Q^8 of multiplicity 3 with minimum distance >= 3 exist?
(L4, prover claudeopus55, round 1.)  Both conditions are necessary for a k = 3 H1 support (Lemma 1).
Encoding: one variable per word of Q^8; exactly 3 of 16 in every four-site fibre (70 * 256 fibres);
binary clauses forbidding pairs at Hamming distance 1 or 2; root word 0 (translation, legitimate for H1).
The solver runs with a wall-clock budget; a timeout is reported as UNKNOWN and is NOT evidence of anything.
If SAT, the support is saved to rooted_global_support_claudeopus55_r1.npy (int8 array of shape (768, 8)).
Usage: python global_sat_claudeopus55_r1.py budget_seconds [solver]
"""
import sys, itertools, time, threading
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

BUDGET = float(sys.argv[1]) if len(sys.argv) > 1 else 600
SOLVER = sys.argv[2] if len(sys.argv) > 2 else 'cadical195'
n, q = 8, 4
words = list(itertools.product(range(q), repeat=n))
pool = IDPool()
var = {y: pool.id(y) for y in words}
clauses = [[var[(0,) * n]]]
for U in itertools.combinations(range(n), 4):
    comp = [s for s in range(n) if s not in U]
    for a in itertools.product(range(q), repeat=4):
        lits = []
        for b in itertools.product(range(q), repeat=4):
            y = [0] * n
            for s, c in zip(U, a):
                y[s] = c
            for s, c in zip(comp, b):
                y[s] = c
            lits.append(var[tuple(y)])
        clauses.extend(CardEnc.equals(lits=lits, bound=3, vpool=pool, encoding=EncType.seqcounter).clauses)
nd = 0
for y in words:
    vy = var[y]
    for d in (1, 2):
        for S in itertools.combinations(range(n), d):
            for repl in itertools.product(range(1, q), repeat=d):
                z = list(y)
                for s, c in zip(S, repl):
                    z[s] = (z[s] + c) % q
                vz = var[tuple(z)]
                if vz > vy:
                    clauses.append([-vy, -vz]); nd += 1
print(f"vars={pool.top} clauses={len(clauses)} distance_clauses={nd}", flush=True)
t = time.time()
s = Solver(name=SOLVER, bootstrap_with=clauses)
timer = threading.Timer(BUDGET, lambda: s.interrupt())
timer.start()
res = s.solve_limited(expect_interrupt=True)
timer.cancel()
print("result:", {True: "SAT", False: "UNSAT", None: "UNKNOWN (budget exhausted)"}[res], f"time={time.time()-t:.1f}s", flush=True)
if res:
    model = set(l for l in s.get_model() if l > 0)
    C = np.array([y for y in words if var[y] in model], dtype=np.int8)
    np.save('rooted_global_support_claudeopus55_r1.npy', C)
    print("saved support of size", len(C))
s.delete()
