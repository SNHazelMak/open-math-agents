"""Referee cross-checks: exact frame orbit sets and a second RUP replay."""

from collections import Counter
import gzip
from itertools import combinations, permutations
import json
from pathlib import Path

import frames  # Sets the numerical-library thread limits before import.
import numpy as np
from pysat.solvers import Minisat22
from traces import formula


HERE = Path(__file__).resolve().parent
TEAM = HERE.parents[2] / "teams" / "885f9caf-6207-4f8d-a41c-d58eac95449e" / "r2-support"


def orbit_check():
    planes = sorted({tuple(sorted((u, v, u ^ v))) for u, v in combinations(range(1, 16), 2)})
    sites = planes + [(u,) for u in range(1, 16)] + [()]
    lookup = {s: i for i, s in enumerate(sites)}
    bases = list(permutations(range(1, 16), 4))
    images = np.zeros((len(bases), 16), dtype=np.uint8)
    basis = np.array(bases, dtype=np.uint8)
    for v in range(1, 16):
        low = v & -v
        images[:, v] = images[:, v ^ low] ^ basis[:, low.bit_length() - 1]
    images = images[(images[:, 1:] != 0).all(axis=1)]
    assert len(images) == 20160
    packed = np.zeros(65536, dtype=np.uint8)
    for i, s in enumerate(sites):
        packed[sum(1 << v for v in s)] = i
    action = np.stack([
        packed[np.sum(1 << images[:, s].astype(np.int32), axis=1, dtype=np.int32)]
        for s in sites
    ], axis=1)
    occ = np.array([1 << b for b in range(42, -1, -6)], dtype=np.uint64)

    def signature(seq):
        # Eight nonnegative six-bit digits, largest significance first.
        return int(np.min(np.sort(action[:, seq], axis=1) @ occ))

    def team_sites(rows):
        for j in range(8):
            a, b = (sum(((row >> (2*j+i)) & 1) << h for h, row in enumerate(rows))
                    for i in range(2))
            yield lookup[tuple(sorted({a, b, a ^ b} - {0}))]

    e, f, maps, size, inc, _ = frames.geometry()
    found = {signature(seq) for seq in frames.catalogue(e, f, maps, size, inc, Counter())}
    logged_rows = []
    with (TEAM / "progress.jsonl").open(encoding="utf8") as stream:
        for line in stream:
            if '"six_frame"' in line:
                row = json.loads(line)
                if row["six_frame"] == 1:
                    logged_rows.clear()
                assert row["six_frame"] == len(logged_rows) + 1
                logged_rows.append(row["rows"])
            elif '"six_done"' in line:
                done = json.loads(line)
                if not done["after"]:
                    assert done["six_done"] == len(logged_rows) == 5114
                    break
        else:
            raise AssertionError("no complete logged enumeration")
    logged = {signature(tuple(team_sites(rows))) for rows in logged_rows}
    assert len(found) == len(logged) == 5114 and found == logged
    print("exact common GL(4,2) multiset orbits:", len(found), flush=True)


def mask_check():
    for relation in (0, 0b1111, 0b111111, 0b1111111):
        shifts = ([1 << j for j in range(1, 7)] + [127] if relation == 0 else
                  [3, 5, 9, 17, 33, 65, 126] if relation == 127 else
                  [3, 5, 64, 3 ^ 5, 3 ^ 64, 5 ^ 64, 3 ^ 5 ^ 64])
        d = {0, 1} if relation == 0 else {0}
        assert len({min(s ^ t for t in d) for s in [0, *shifts]}) == 8
        demanded = {s ^ t ^ u for s, t in combinations([0, *shifts], 2) for u in d} | d
        assert all((s & relation).bit_count() % 2 == 0 and s.bit_count() != 4 for s in demanded)
    print("all four quotient-mask cases checked", flush=True)


def rup_check():
    for log, expected in (("satcheck.jsonl", 27623), ("progress.jsonl", 24744)):
        with (TEAM / log).open(encoding="utf8") as stream:
            record = next(json.loads(line) for line in stream if '"proof"' in line)
        f = TEAM / record["proof"]
        proof = []
        with gzip.open(f, "rt", encoding="ascii") as stream:
            for lines, line in enumerate(stream, 1):
                fields = line.split()
                delete = fields[0] == "d"
                *clause, zero = map(int, fields[delete:])
                assert zero == 0 and all(clause) and (not delete or clause)
                if not delete:
                    proof.append(clause)
        assert lines == record["lines"] and proof[-1] == []
        with Minisat22(bootstrap_with=formula(record["checks"])) as checker:
            for k, clause in enumerate(proof, 1):
                propagated, _ = checker.propagate(assumptions=[-x for x in clause])
                assert not propagated, (f.name, k)
                if not checker.add_clause(clause, no_return=False):
                    break
            else:
                raise AssertionError("no root conflict")
        assert k == expected
        print(f.name, "MiniSat RUP root conflict at addition", k, flush=True)


if __name__ == "__main__":
    mask_check()
    orbit_check()
    rup_check()
