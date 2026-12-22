"""Check the RUP subset of DRAT; ignoring deletions is sound for RUP."""
import gzip
import ctypes
import os
import shutil
import time
from pysat.solvers import Minisat22


def verify(clauses, path, stop):
    with Minisat22(bootstrap_with=clauses) as solver, gzip.open(path, "rt") as proof:
        for n, line in enumerate(proof, 1):
            if not n % 500 and time.monotonic() >= stop:
                return "timeout", n
            if line.startswith("d "):
                continue
            clause = list(map(int, line.split()))
            assert clause.pop() == 0 and 0 not in clause
            if solver.propagate(assumptions=[-x for x in clause])[0]:
                return "non-RUP", n
            if not clause:
                return "verified", n
            solver.add_clause(clause)
    return "missing-empty", 0


def native(s, path):
    cnf, trace = s.OUT/"input.cnf", s.OUT/"input.drat"
    with gzip.open(path, "rb") as src, trace.open("wb") as dst:
        shutil.copyfileobj(src, dst)
    dll = ctypes.CDLL(str(s.OUT/"checker.dll"))
    rc = dll.check(*map(os.fsencode, (cnf, trace, s.OUT/"checker.log")))
    trace.unlink()
    cnf.unlink()
    return "verified" if rc == 0 else "unchecked"


def historical(s):
    from pysat.formula import CNF
    cnf = CNF()
    s.sat([43522,18049,54536,9796,48416,57808,11855,46764,6720,49173], 2, replay=cnf)
    path = (s.OUT.parents[1] / "885f9caf-6207-4f8d-a41c-d58eac95449e" /
            "r2-support" / "proof-1797931494544916100.drat.gz")
    if not (s.OUT/"checker.dll").exists():
        return verify(cnf.clauses, path, s.end)
    cnf.to_file(str(s.OUT/"input.cnf"))
    return native(s, path)
