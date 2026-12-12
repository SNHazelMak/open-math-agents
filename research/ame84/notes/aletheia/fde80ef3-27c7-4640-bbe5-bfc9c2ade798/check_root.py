"""Re-encode the fourteen immediate rooted contradictions from physical words."""
from collections import defaultdict
from itertools import combinations
import json

from pysat.formula import CNF
from pysat.solvers import Solver

from check_census import HERE, rows
from check_fourier import freq_masks, generate, initial, planes, physical
from check_rup import Propagation


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    methods = json.loads((HERE / "rare_methods.json").read_text())
    ones = freq_masks(1024)
    proofs = {}
    for row in rows():
        key = row["key"]
        if methods.get(str(key)) != "root_sat":
            continue
        pl = planes(physical(row["conf"]), 8)
        allowed = generate(initial(pl, 8, ones)[0], ones, keep=True)
        assert isinstance(allowed, list)
        planes_by_dir = defaultdict(set)
        for t, p in pl.items():
            for d in p:
                planes_by_dir[d].add(pl[255^t])
        variables = {}
        F = CNF(from_clauses=[[-1]])
        def atom(d, e):
            return 1 if not e else variables.setdefault(tuple(sorted([d, e])), 2+len(variables))
        for d, opposite in sorted(planes_by_dir.items()):
            space = {0}
            for p in sorted(opposite):
                for e in p:
                    space |= {v^e for v in space}
            for p in sorted(opposite):
                for y in sorted(space):
                    quartet = [y]+[y^e for e in p]
                    if min(quartet) == y:
                        for triple in combinations([atom(d, v) for v in quartet], 3):
                            F.append(triple)
                            F.append([-v for v in triple])
            for e in sorted(space-{0}):
                met = ones[e] & allowed[d]
                if met and met != allowed[d]:
                    continue
                sign = -1 if met else 1
                for y in sorted(space):
                    if y < y^e:
                        a, b = atom(d, y), sign*atom(d, y^e)
                        F.append([-a, b])
                        F.append([a, -b])
        with Solver(name="glucose4", bootstrap_with=F, with_proof=True) as s:
            assert s.solve() is False
            proof = [list(map(int, x.split()[:-1])) for x in s.get_proof() if not x.startswith("d")]
        if not proof or proof[-1]:
            proof.append([])
        p = Propagation(F)
        for c in proof:
            assert p.rup(c)
            p.add(c)
        proofs[key] = proof
    assert len(proofs) == 14
    (HERE / "root_rup.json").write_text(json.dumps(proofs, sort_keys=True, separators=(",", ":"))+"\n")
    print("Independently rebuilt and RUP-checked 14 rooted CNFs; additions per key:",
          sorted((k, len(p)) for k, p in proofs.items()))


if __name__ == "__main__":
    main()
