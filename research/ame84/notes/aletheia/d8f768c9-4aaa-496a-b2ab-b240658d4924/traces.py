"""Rebuild the two initial k=2 counter formulas and check DRAT additions by RUP."""
import os
for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMBA_NUM_THREADS"):
    os.environ[name] = "1"

from array import array
import gzip
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import numpy as np
from numba import njit
import pysat
from pysat.card import CardEnc, EncType


def formula(rows):
    n = 1 << len(rows)

    def syndrome(v):
        return sum(((v & h).bit_count() & 1) << j for j, h in enumerate(reversed(rows)))

    cols = [syndrome(1 << j) for j in range(16)]

    def image(sites):
        result = {0}
        for i in sites:
            for c in cols[2*i:2*i+2]:
                result |= {x ^ c for x in result}
        return sorted(result)

    assert len(image(range(8))) == n
    yield [1]
    for t in sorted({syndrome(v) for v in range(1, 65536)
                     if ((v | v >> 1) & 0x5555).bit_count() <= 2}):
        yield [-1-t]
    top = n
    groups = dict.fromkeys(tuple(image(side)) for side in combinations(range(8), 4))
    for i, group in enumerate(groups):
        assert len(group) in (128, 256)
        available = set(range(n))
        while available:
            rep = min(available)
            block = [rep ^ x for x in group]
            available.difference_update(block)
            enc = CardEnc.atmost if i else CardEnc.equals
            cnf = enc([x + 1 for x in block], bound=len(group)//128,
                      top_id=top, encoding=EncType.seqcounter)
            top = max(top, cnf.nv)
            yield from cnf.clauses
    print("partitions", len(groups), "variables", top)


@njit
def push(x, val, trail, end):
    if val[x] < 0:
        return -1
    if val[x] > 0:
        return end
    val[x], val[-x] = 1, -1
    trail[end] = x
    return end + 1


@njit
def propagate(data, start, head, link, val, trail, begin, end):
    while begin < end:
        false_lit = -trail[begin]
        begin += 1
        prev = -1
        node = head[false_lit]
        while node != -1:
            k = node // 2
            first, stop = start[k], start[k+1]
            slot = first + node % 2
            other = data[first + 1 - node % 2]
            nxt = link[node]
            if val[other] <= 0:
                for pos in range(first + 2, stop):
                    z = data[pos]
                    if val[z] >= 0:
                        data[pos], data[slot] = false_lit, z
                        if prev == -1:
                            head[false_lit] = nxt
                        else:
                            link[prev] = nxt
                        link[node], head[z] = head[z], node
                        break
                else:
                    prev = node
                    if val[other] < 0:
                        return -1, end
                    end = push(other, val, trail, end)
            else:
                prev = node
            node = nxt
    return end, end


@njit
def check(data, start, base, nvars):
    # Two watched positions per nonsatisfied clause. Literal -j indexes the
    # right end of a (2*nvars+1)-element array, disjoint from positive IDs.
    head = np.full(2*nvars+1, -1, dtype=np.int64)
    link = np.full(2*len(start), -1, dtype=np.int64)
    val = np.zeros(2*nvars+1, dtype=np.int8)
    trail = np.empty(nvars, dtype=np.int32)
    root = 0
    for k in range(len(start) - 1):
        first, stop = start[k], start[k+1]
        if k >= base:
            end = root
            for z in data[first:stop]:
                if val[z] > 0:
                    ok = True
                    break
                end = push(-z, val, trail, end)
            else:
                status, end = propagate(data, start, head, link, val, trail, root, end)
                ok = status == -1
            for j in range(root, end):
                val[trail[j]], val[-trail[j]] = 0, 0
            if not ok:
                return False, k - base + 1

        # Permanent root assignments never roll back. Discard a satisfied
        # clause, propagate a unit, or watch its first two unassigned literals.
        free = 0
        for j in range(first, stop):
            z = data[j]
            if val[z] > 0:
                free = 3
                break
            if val[z] == 0 and free < 2:
                data[first+free], data[j] = z, data[first+free]
                free += 1
        if free == 0:
            return True, k - base + 1
        if free == 1:
            end = push(data[first], val, trail, root)
            root, _ = propagate(data, start, head, link, val, trail, root, end)
            if root == -1:
                return True, k - base + 1
        elif free == 2:
            for i in range(2):
                x = data[first+i]
                node = 2*k+i
                link[node], head[x] = head[x], node
    return False, -1


def replay(rec, folder):
    f = folder / rec["proof"]
    print(f.name, "compressed sha256", sha256(f.read_bytes()).hexdigest())
    data, start = array("i"), array("q", [0])
    digest = sha256()
    for clause in formula(rec["checks"]):
        digest.update((" ".join(map(str, clause)) + " 0\n").encode("ascii"))
        data.extend(clause)
        start.append(len(data))
    base = len(start) - 1
    nvars = max(map(abs, data))
    print("clauses", base, "sha256 (DIMACS body, LF)", digest.hexdigest())
    with gzip.open(f, "rt", encoding="ascii") as stream:
        for lines, row in enumerate(stream, 1):
            if row.startswith("d "):
                continue
            clause = list(map(int, row.split()))
            assert clause.pop() == 0 and all(0 < abs(x) <= nvars for x in clause)
            data.extend(clause)
            start.append(len(data))
    assert lines == rec["lines"] and not clause and data.itemsize == 4
    ok, step = check(np.frombuffer(data, np.int32), np.frombuffer(start, np.int64), base, nvars)
    print("lines", lines, "additions", len(start)-1-base, "root conflict", ok, "addition", step)
    assert ok


if __name__ == "__main__":
    print("python-sat", pysat.__version__)
    # The first three clauses admit x=true, y=true; adding the fourth
    # excludes this assignment and makes x a RUP unit producing conflict.
    for stop, expected in ((6, False), (8, True)):
        data = np.array([1, 2, -1, 2, 1, -2, -1, -2][:stop] + [1 if expected else -1], np.int32)
        offsets = np.array([*range(0, stop+1, 2), stop+1], np.int64)
        assert check(data, offsets, stop // 2, 2) == (expected, 1)
    folder = Path(__file__).resolve().parents[3] / "teams" / "885f9caf-6207-4f8d-a41c-d58eac95449e" / "r2-support"
    for log in ("satcheck.jsonl", "progress.jsonl"):
        with (folder / log).open(encoding="utf8") as stream:
            record = next(json.loads(line) for line in stream if '"proof"' in line)
        replay(record, folder)
