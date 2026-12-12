"""Small independent RUP-only checker. Deletions can safely be ignored."""
import gzip
import hashlib
import sys

from pysat.formula import CNF
from pysat.solvers import Solver

from check_census import EXACT, HERE


class Propagation:
    def __init__(self, formula):
        self.watch = [[] for _ in range(2*formula.nv+1)]
        self.values = [0]*(formula.nv+1)
        self.units = []
        self.empty = False
        for clause in formula.clauses:
            self.add(clause)

    def add(self, clause):
        c = list(dict.fromkeys(clause))
        if any(-v in c for v in c):
            return
        if len(c) == 0:
            self.empty = True
        elif len(c) == 1:
            self.units += c
        else:
            self.watch[c[0]].append(c)
            self.watch[c[1]].append(c)

    def rup(self, clause):
        if self.empty:
            return True
        trail = []
        val = self.values

        def place(v):
            a, z = abs(v), (1 if v > 0 else -1)
            if not val[a]:
                trail.append(v)
                val[a] = z
            return val[a] == z

        try:
            if not all(place(v) for v in self.units) or not all(place(-v) for v in clause):
                return True
            for v in trail:
                w = self.watch[-v]
                j = 0
                while j < len(w):
                    c = w[j]
                    if c[0] == -v:
                        c[0], c[1] = c[1], c[0]
                    assert c[1] == -v
                    if val[abs(c[0])]*c[0] <= 0:
                        for k in range(2, len(c)):
                            if val[abs(c[k])]*c[k] >= 0:
                                c[1], c[k] = c[k], c[1]
                                self.watch[c[1]].append(c)
                                w[j] = w[-1]
                                w.pop()
                                break
                        else:
                            if not place(c[0]):
                                return True
                            j += 1
                        continue
                    j += 1
            return False
        finally:
            for v in trail:
                val[abs(v)] = 0


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    for fn in sorted(EXACT.glob("s3_*.cnf.gz")):
        raw = gzip.decompress(fn.read_bytes())
        f = CNF(from_string=raw.decode("ascii"))
        dest = HERE / fn.name.replace(".cnf.", ".rup.")
        if "--stored" in sys.argv:
            lines = gzip.decompress(dest.read_bytes()).decode().splitlines()
        else:
            with Solver(name="glucose4", bootstrap_with=f, with_proof=True) as s:
                assert s.solve() is False
                lines = [row for row in s.get_proof() if not row.startswith("d")]
        proof = []
        for line in lines:
            terms = list(map(int, line.split()))
            assert terms[-1] == 0 and all(0 < abs(v) <= f.nv for v in terms[:-1])
            proof.append(terms[:-1])
        assert proof and proof[-1] == []
        p = Propagation(f)
        for row in proof:
            assert p.rup(row)
            p.add(row)
        trace = "".join(" ".join([*map(str, c), "0"])+"\n" for c in proof)
        if "--stored" not in sys.argv:
            dest.write_bytes(gzip.compress(trace.encode(), mtime=0))
        print(fn.name, hashlib.sha256(raw).hexdigest(), f.nv, len(f.clauses), len(proof), "verified RUP additions")


if __name__ == "__main__":
    main()
