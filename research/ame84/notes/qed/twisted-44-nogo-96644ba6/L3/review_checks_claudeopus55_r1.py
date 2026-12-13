"""Independent exact checks: physical chart, witnesses, and Gram feasibility."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

import numpy as np
from scipy.sparse import csr_matrix


# Only the input stabilizer data and seed-word order are transcribed from model.py.
GENS = ((0, 12699, 2), (0, 39729, 2), (4097, 2430, 2), (68, 18224, 2), (10, 7217, 2),
        (49155, 217, 3), (43010, 6647, 2), (33795, 261, 3), (41474, 6180, 2),
        (41220, 22053, 1), (8320, 18480, 0), (32800, 135, 2), (40980, 2214, 3))
SEEDS = (1, 5, 16, 20, 34, 38, 51, 55)
PHASE = ((1, 0), (0, 1), (-1, 0), (0, -1))
A_REPS = {"0123", "0124", "0145", "0236", "0367"}
B_REPS = {"0126", "0134", "0135", "0136", "0147"}
C_REPS = {"0246", "0127", "0235"}


def literal_twist():
    pi = (4, 3, 6, 7, 2, 1, 0, 5)
    words = np.arange(4**8, dtype=np.int64)
    digits = [(words >> (2 * (7 - j))) & 3 for j in range(8)]
    target = sum(digits[j] << (2 * (7 - pi[j])) for j in range(8))
    signs = 1 - 2 * (((target >> 15) ^ (target >> 13)) & 1)

    def act(z):
        out = np.zeros_like(z)
        out[:, target] = z * signs
        return out

    return act


def chart_tensors():
    labels = {0}
    for a, b, k in GENS:
        assert ((a & b).bit_count() - k) % 2 == 0
        assert all(((a & bb).bit_count() + (b & aa).bit_count()) % 2 == 0 for aa, bb, _ in GENS)
        p = (a << 16) | b
        assert p not in labels
        labels |= {q ^ p for q in labels}
    assert len(labels) == 2**13
    claimed = np.zeros((8, 2, 4**8), dtype=np.int64)
    used = set()
    for j, seed in enumerate(SEEDS):
        phases = {seed: 0}
        todo = [seed]
        for x in todo:
            for a, b, k in GENS:
                y = x ^ a
                ph = (phases[x] + 2 * ((x & b).bit_count() % 2) - k) % 4
                if y in phases:
                    assert phases[y] == ph
                else:
                    todo.append(y)
                    phases[y] = ph
        assert len(phases) == 2048 and used.isdisjoint(phases)
        used.update(phases)
        for x, ph in phases.items():
            claimed[j, :, x] = PHASE[ph]
    act = literal_twist()
    # The eight nonzero, disjoint columns exhaust the stabilizer code:
    # its projector has trace 2^16 / 2^13 by independence.
    pairs = []
    for j, z in enumerate(claimed):
        tz = act(z)
        matches = [(k, ph) for k, v in enumerate(claimed)
                   for ph in range(4)
                   if np.array_equal(tz, np.stack((v, np.stack((-v[1], v[0])), -v,
                                                   np.stack((v[1], -v[0]))))[ph])]
        assert len(matches) == 1
        pairs.append(matches[0])
    assert all(pairs[pairs[j][0]][0] == j and pairs[j][0] != j for j in range(8))
    assert all((pairs[k][1] + ph) % 4 == 2 for k, ph in pairs)
    times_i = lambda z: np.stack((-z[1], z[0]))
    c = np.stack((claimed[0] + times_i(claimed[2]), claimed[1] - claimed[6],
                  claimed[3] - claimed[4], claimed[5] + times_i(claimed[7])))
    for z in c:
        assert np.array_equal(act(z), -times_i(z))
    q = np.concatenate((c, np.stack([times_i(z) for z in c])))
    assert np.array_equal(q.reshape(8, -1) @ q.reshape(8, -1).T, 4096 * np.eye(8, dtype=np.int64))
    print("EXACT: literal T on the eight stabilizer columns has four two-cycles with square -1.")
    return q


def flat_parts(z, cut):
    order = cut + tuple(j for j in range(8) if j not in cut)
    return tuple(csr_matrix(part.reshape((4,) * 8).transpose(order).reshape(256, 256)) for part in z)


def conj_cross(z, w):
    a, b = z
    c, d = w
    return a @ c.T + b @ d.T, b @ c.T - a @ d.T


def check_physical_chart():
    import sympy as sp

    q = chart_tensors()
    terms = list(combinations_with_replacement(range(8), 2))
    x = sp.symbols("r:4") + sp.symbols("s:4")
    fs = {}
    masks = [set(), set()]
    witnesses = [sum(q[j] * a for j, a in enumerate(vals)) for vals in
                 [(1, 1, 1, 0, 0, 0, 0, -1), (1, 1, 0, 1, 0, 0, 1, 0)]]
    for cut in combinations(range(8), 4):
        if 0 not in cut:
            continue
        name = "".join(map(str, cut))
        for mask, z in zip(masks, witnesses):
            assert np.array_equal(literal_twist()(z), np.stack((z[1], -z[0])))
            assert int(np.sum(z * z)) == 16384
            real, imag = conj_cross(flat_parts(z, cut), flat_parts(z, cut))
            if imag.nnz == 0 and real.nnz == 256 and np.all(real.diagonal() == 64):
                mask.add(name)
        if name not in A_REPS | B_REPS | C_REPS:
            continue
        parts = [flat_parts(z, cut) for z in q]
        hs = []
        for j, k in terms:
            r, s = conj_cross(parts[j], parts[k])
            if j != k:
                r, s = r + r.T, s - s.T
            hs.append((r, s))
        coeff = defaultdict(int)
        for j, k in combinations_with_replacement(range(len(terms)), 2):
            value = sum(int(a.multiply(b).sum()) for a, b in zip(hs[j], hs[k]))
            coeff[tuple(sorted(terms[j] + terms[k]))] += (1 if j == k else 2) * value
        raw = sum(c * sp.prod(x[j] for j in t) for t, c in coeff.items() if c)
        fs[name] = sp.expand(raw / 65536 - sum(t*t for t in x)**2)
    for mask, bad in zip(masks, (A_REPS, B_REPS)):
        assert len(mask) == 19 and mask.intersection(A_REPS | B_REPS | C_REPS) == (A_REPS | B_REPS | C_REPS) - bad
        print("EXACT: physical Gaussian-integer witness flat cuts:", " ".join(sorted(mask)))
    a, b, c = [fs[r] for r in ("0123", "0126", "0246")]
    for polynomial, cls in ((a, A_REPS), (b, B_REPS), (c, C_REPS)):
        assert all(fs[name] == polynomial for name in cls)
    r0, r1, r2, r3, s0, s1, s2, s3 = x
    p = [x[j]**2 + x[j+4]**2 for j in range(4)]
    e, o = p[0] + p[3], p[1] + p[2]
    spread = (p[0] - p[3])**2 + (p[1] - p[2])**2
    xy = 2 * (r0*r3 + s0*s3 - r1*r2 - s1*s2)
    s = 2 * (r0*r1 + s0*s1 + r2*r3 + s2*s3 - r0*s2 + s0*r2 + r1*s3 - s1*r3)
    l = 2 * (r0*r2 + s0*s2 + r1*r3 + s1*s3 - r0*s1 + s0*r1 + r2*s3 - s2*r3)
    assert sp.expand(c - (e-o)**2 - 2*spread) == 0
    assert sp.expand(a + b - 2*e*o - xy**2 - spread - (s*s + l*l)/2) == 0
    print("EXACT: all three quartic classes and both identities verified from physical cut matrices.")


def check_gram():
    words = list(product(range(4), repeat=4))
    n = 7
    f = Fraction
    moments = {w: [[f(0) for _ in range(n)] for _ in range(n)] for w in range(1, 5)}
    for mask in range(16):
        keep = [j for j in range(4) if mask >> j & 1]
        maps = [defaultdict(int) for _ in range(n)]
        for x in words:
            y, sg = x, 1
            for partial in maps:
                y = y[-1:] + y[:-1]
                sg *= 1 if y[0] < 2 else -1
                if all(x[j] == y[j] for j in range(4) if j not in keep):
                    partial[tuple(x[j] for j in keep), tuple(y[j] for j in keep)] += sg
        for j, k in product(range(n), repeat=2):
            q = f(sum(v * maps[k].get(label, 0) for label, v in maps[j].items()), 4**(8-len(keep)))
            for sup in range(16):
                if sup and sup & mask == mask:
                    w = sup.bit_count()
                    moments[w][j][k] += (-1)**(w-len(keep)) * q
    existing = np.load(Path(__file__).with_name("ralg_gram_claudeopus55_r1.npy"))
    assert all(moments[w][j][k] == f(existing[w, j+1, k+1])
               for w, j, k in product(range(1, 5), range(n), range(n)))
    assert all(sum(moments[w][j][k] for w in range(1, 5)) == (j == k)
               for j, k in product(range(n), repeat=2))
    g = moments[4]
    lower = min(g[j][j] - sum(abs(g[j][k]) for k in range(n) if k != j) for j in range(n))
    assert lower == f(383, 512) and lower > f(1, 2)
    print("EXACT: independent integer partial traces and inclusion-exclusion reproduce the Gram data.")
    print("EXACT: normalized G_4 >= 383/512 I; hence G_4 + M*G_4 M - I >= 127/256 I for all characters.")


if __name__ == "__main__":
    check_gram()
    check_physical_chart()
