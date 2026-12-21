"""Independent exact C1 audit; no imports from the prover or Cayley modules."""

from itertools import combinations, product
from pathlib import Path

import numpy as np


A, B = (0, 4, 2, 6), (1, 3, 7, 5)
ORDER = A + B
PI = (4, 3, 6, 7, 2, 1, 0, 5)
G = 0xAAAA
AMASK = sum(3 << (2*j) for j in A)
BMASK = 0xFFFF ^ AMASK
PRETWIST = (2 << (2*PI.index(0))) | (2 << (2*PI.index(1)))


def physical_cuts():
    seen, reps = set(), []
    for cut in combinations(range(8), 4):
        if 0 not in cut or cut in seen:
            continue
        orbit = set()
        c = set(cut)
        for _ in range(4):
            orbit.add(tuple(sorted(c if 0 in c else set(range(8)) - c)))
            c = {PI[j] for j in c}
        assert min(orbit) == cut
        seen.update(orbit)
        if set(cut) not in (set(A), set(B)):
            reps.append(cut)
    assert len(seen) == 35 and len(reps) == 12
    return reps


def permute(w, dest):
    return sum(((w >> (2*j)) & 3) << (2*dest[j]) for j in range(8))


def census():
    rotation = [permute(w, PI) for w in range(65536)]
    packing = [permute(w, tuple(ORDER.index(j) for j in range(8)))
               for w in range(65536)]
    seen = set()
    totals = [0, 0, 0]
    for cut in physical_cuts():
        masks = [sum(d << (2*j) for d, j in zip(digits, cut))
                 for digits in product(range(4), repeat=4)]
        rows = set()
        for x, z in product(masks, repeat=2):
            if not ((x | z) & AMASK and (x | z) & BMASK):
                continue
            totals[0] += 1
            if (x & G).bit_count() & 1:
                continue
            totals[1] += 1
            killed, signs, rot_phase = False, {}, 0
            for _ in range(4):
                z1 = z ^ G
                mul_phase = ((x & z).bit_count() - (x & z1).bit_count()) % 4
                assert mul_phase in (0, 2)
                for zz, phase in ((z, rot_phase), (z1, rot_phase ^ mul_phase)):
                    assert x or zz, "mixed orbit hit identity"
                    key = (packing[zz] << 16) | packing[x]
                    killed |= (not ((x | zz) & AMASK and (x | zz) & BMASK)
                               or signs.get(key, phase) != phase)
                    signs[key] = phase
                rot_phase ^= 2 * ((x & PRETWIST).bit_count() & 1)
                x, z = rotation[x], rotation[z]
            assert rot_phase == 0
            if not killed:
                totals[2] += 1
                rows.add(min(signs))
        seen.update(rows)
        print(f"{''.join(map(str, cut))}: {len(rows)} retained rows")
    expected = np.load(Path(__file__).with_name("retained_labels_claudeopus55_r1.npy"),
                       allow_pickle=False)
    assert totals == [765900, 382956, 382732]
    assert len(seen) == 299140 and sorted(seen) == expected.tolist()
    print(f"Counts {totals}; all {len(seen)} labels match the archive exactly.")


def shell_examples():
    # R_H^4 is the permutation S: flip every high bit. For every one-site
    # generator P_j, no entry of S and P_j can contribute to tr(S P_j).
    def r(w):
        digits = [(w >> (2*j)) & 3 for j in range(4)]
        return sum(d << (2*j) for j, d in enumerate([digits[3] ^ 2, *digits[:3]]))

    for w in range(256):
        assert r(r(r(r(w)))) == (w ^ 0xAA)
        assert all((w ^ (x << (2*j))) != (w ^ 0xAA)
                   for x, j in product(range(4), repeat=2))
    # U0 commutes with S by the checked -i intertwiner and (-i)^4=1,
    # so the same trace vanishing holds for its conjugated generators.
    t = 16
    den, alpha, beta = 1 + t*t, 1 - t*t, 2*t
    # H=tS, V=(alpha I + i beta S)/den, S^2=I; compare E1 coefficients.
    assert (alpha + t*beta, beta - t*alpha) == (den, t*den)
    assert alpha**2 + beta**2 == den**2 and 256*t*t > 65280
    print(f"Exact gauged E1 point H=16 R_H^4: tr(H^2)={256*t*t}, above upper shell.")
    # Complexified H=2iS gives V=(5I-4S)/(-3), which has eigenvalues -1/3 and -3.
    assert (5 + 2*(-4), -4 + 2*5) == (-3, 6)
    print("Complexified gauged E1 point H=2i R_H^4: V is not unitary.")


if __name__ == "__main__":
    census()
    shell_examples()
