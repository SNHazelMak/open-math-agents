"""Equal-digit and geometric words: is trace-zero q ever an integer > digits?"""
import importlib.util
# reuse q_of by exec of the class file without the scan — copy minimal by running functions
# We'll import by loading and the module runs scan. Avoid. Inline a call via subprocess? 
# Just duplicate a thin wrapper: run q_of from probe_parity by extracting.
import runpy
import sys
# Monkeypatch: load definitions only
ns = {}
src = open(r"research\oeis-a233592\rounds\r06\gen3\probe_parity.py", encoding="utf-8").read()
src = src.split("print(\"good-case")[0]
exec(src, ns)
q_of = ns["q_of"]

print("equal digits")
for n in range(2, 6):
    for m in range(1, 9):
        r = q_of([m] * n)
        flag = ""
        if hasattr(r, "denominator") and r.denominator == 1 and r > m:
            flag = " INTEGER-TAIL-CANDIDATE"
        print(n, m, r, flag)

print("geometric 1,1,...,1,m")
for n_ones in range(1, 5):
    for m in range(1, 12):
        # backward: last pre-tail digit is the large one, then ones
        digs = [m] + [1] * n_ones
        r = q_of(digs)
        if hasattr(r, "denominator") and r.denominator == 1 and r > m:
            print(" hit", digs, r)
print("done geometric scan")
