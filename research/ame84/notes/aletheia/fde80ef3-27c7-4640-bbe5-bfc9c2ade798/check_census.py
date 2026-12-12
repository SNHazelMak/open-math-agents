"""Independent fixed-frame counting and orbit partition; never read root_* caches."""
import itertools as it
import json
import math
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CENSUS = ROOT / "teams" / "94ee27fe-eb79-4799-bfb6-d204e1856096" / "exact"
EXACT = ROOT / "teams" / "ca83a689-b37d-483d-9928-ee5b6cd96469" / "exact"
SUB = [(0,)] + [(0, i) for i in range(1, 64)] + sorted({
    tuple(sorted((0, a, b, a ^ b))) for a, b in it.combinations(range(1, 64), 2)
})
IDX = {s: i for i, s in enumerate(SUB)}
FRAME = [IDX[tuple(i << j for i in range(4))] for j in (4, 2, 0)]


def rows():
    return [json.loads(s) for s in (CENSUS / "classes.jsonl").read_text().splitlines()]


def table(basis):
    a = [0]
    for v in basis:
        a += [w ^ v for w in a]
    return a


def no_frame():
    # Suffix (A5,A6,A7,A8) with A5 >= 56, sum 63; dual enumerator integral.
    def K(j, w):
        return sum((-1)**i * 3**(j-i) * math.comb(w, i) * math.comb(8-w, j-i)
                   for i in range(j+1))
    count = 0
    for a in range(56, 64):
        for b in range(64-a):
            for c in range(64-a-b):
                A = [1, 0, 0, 0, 0, a, b, c, 63-a-b-c]
                dual = [sum(x*K(j, w) for w, x in enumerate(A)) for j in range(9)]
                assert any(x < 0 or x % 64 for x in dual)
                count += 1
    return count


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    print("No-frame spectra rejected:", no_frame(), flush=True)
    m = len(SUB)
    perms = []
    for order in it.permutations(range(3)):
        bases = [it.permutations(SUB[FRAME[i]][1:], 2) for i in order]
        for b in it.product(*bases):
            lut = table(it.chain.from_iterable(b))
            perms.append([IDX[tuple(sorted(lut[x] for x in s))] for s in SUB])
    perm = np.array(perms, dtype=np.int16)
    assert m == 715 and len(np.unique(perm, axis=0)) == 1296
    label = perm.min(axis=0)
    order = np.lexsort((np.arange(m), label))
    rank = np.argsort(order)
    h = rank[perm[:, order]].astype(np.int16)
    reps = {i for i in range(m) if h[:, i].min() == i}
    wt = np.array([m**k for k in range(4, -1, -1)], dtype=np.int64)
    H = [tuple(a for a in range(1, 64) if all((a & x).bit_count() % 2 == 0 for x in s))
         for s in SUB]
    blocked = [sum(1 << i for i, sid in enumerate(order) if a in H[sid]) for a in range(64)]
    init = [sum(a in H[s] for s in FRAME) for a in range(64)]
    allowed = (1 << m) - 1
    for a, v in enumerate(init):
        if v == 3:
            allowed &= ~blocked[a]
    # Direct leaf count: only the FIRST rank is orbit-normalized; thereafter
    # take ALL nondecreasing legal choices, including repetitions. At depth 4
    # count legal fifth choices directly (one bit per choice).
    def count(k, i, legal):
        if k == 1:
            return (legal >> i).bit_count()
        return sum(advance(k-1, j, legal) for j in select((legal >> i) << i))

    def select(mask):
        while mask:
            b = mask & -mask
            yield b.bit_length()-1
            mask ^= b

    def advance(k, i, legal):
        hs = H[order[i]]
        for a in hs:
            init[a] += 1
            if init[a] == 3:
                legal &= ~blocked[a]
        n = count(k, i, legal)
        for a in hs:
            init[a] -= 1
        return n

    mass = sum(advance(4, i, allowed) for i in reps if allowed >> i & 1)
    print("Direct fixed-frame, first-rank-normalized leaves:", mass, flush=True)
    # Rebuild EACH marked-frame type from its physical subspaces, not from its
    # encoded integers. Compare its entire H-orbit's eligible mass to the DFS.
    seen = set()
    orbit_mass = 0
    root_files = set()
    for f in CENSUS.glob("root_*.json"):
        root_files.update(json.loads(f.read_text()))
    lookup = np.zeros(64**3, dtype=np.int16)
    for i, s in enumerate(SUB):
        padded = sorted([*s[1:], *([0]*(4-len(s)))])
        lookup[padded[0] + 64*padded[1] + 4096*padded[2]] = i
    trip = np.array([sorted([*s[1:], *([0]*(4-len(s)))]) for s in SUB])
    records = rows()
    for record in records:
        conf = record["conf"]
        assert conf[:3] == FRAME
        assert max(sum(a in H[s] for s in conf) for a in range(1, 64)) <= 3
        forms = set()
        for t in it.combinations(range(8), 3):
            basis = [x for i in t for x in SUB[conf[i]][1:3]]
            direct = table(basis)
            if len(set(direct)) != 64:
                continue
            inv = np.argsort(direct)
            image = np.sort(inv[trip[[s for j, s in enumerate(conf) if j not in t]]], axis=1)
            others = rank[lookup[image @ [1, 64, 4096]]]
            all_h = np.sort(h[:, others], axis=1)
            key = int((all_h @ wt).min())
            if t == (0, 1, 2):
                assert key == record["key"]
            if key not in forms:
                forms.add(key)
                unique = np.unique(all_h, axis=0)
                orbit_mass += sum(int(i) in reps for i in unique[:, 0])
        assert record["key"] == min(forms)
        assert sorted(forms) == record["forms"] and seen.isdisjoint(forms)
        seen |= forms
    assert seen == root_files and orbit_mass == mass == 1367820
    assert (len(seen), len(records)) == (51335, 1579)
    print("Disjoint legal rooted types, unrooted orbits, reconstructed mass:",
          len(seen), len(records), orbit_mass)


if __name__ == "__main__":
    main()
