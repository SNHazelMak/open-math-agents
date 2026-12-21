"""Independent checks of literal projection, physical supports, and the twirl."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
import json
import os
from pathlib import Path
import sys

for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"
import numpy as np

from literal import projector_num

HERE = Path(__file__).resolve().parent
NOTES = HERE.parents[1]
sys.path.insert(0, str(NOTES / "qed" / "twisted-44-nogo-96644ba6" / "L3"))
from transport_verify_r1 import matrix

S = np.arange(65536, dtype=np.int64)
POP = np.array([s.bit_count() for s in range(65536)], dtype=np.int64)
SIGN = 1 - 2 * (POP & 1)


def rotate_half(t):
    return (t % 64) * 4 + t // 64


P = rotate_half(S % 256) + 256 * rotate_half(S // 256)


def direct_projection():
    perms, signs = [S], [np.ones_like(S)]
    for _ in range(7):
        perms.append(P[perms[-1]])
        signs.append(signs[-1] * SIGN[perms[-1] & 0x0202])

    def coeff(u, v):
        xu, zu = u % 65536, u // 65536
        xv, zv = v % 65536, v // 65536
        herm = (xu & zu).bit_count() + (xv & zv).bit_count()
        t = 0
        for b in range(8):
            mid = perms[b] ^ xv
            ws = signs[b] * SIGN[perms[b] & zv]
            for a in range(8):
                end = perms[a][mid]
                keep = (end ^ xu) == S
                tr = np.sum(ws[keep] * signs[a][mid[keep]] * SIGN[end[keep] & zu])
                t += 1j ** ((a + b + herm) % 4) * int(tr)
        return t

    g = 0xaaaa << 16
    cases = [(0, 0), (g, 0), (0x0202 << 16, 0), (2, 2), (2, 0), (1, 4),
             (1, 1 ^ g), (0x20000, 0x80000), (0x8000, 0x0002)]
    values = [coeff(u, v) for u, v in cases]
    assert values == [projector_num(u, v) for u, v in cases]
    assert values[0] == values[1] == 524288 and values[3] == 0
    assert sum(bool(v) for v in values) >= 5
    print("Nine full-Hilbert-space coefficient projector probes, including nonzero offdiagonals:",
          [int(v.real) for v in values])


def sp(u, v):
    return (((u & 3) & (v >> 2)) ^ ((v & 3) & (u >> 2))).bit_count() & 1


def local_phase(u, v):
    def q(a):
        return ((a & 3) & (a >> 2)).bit_count()
    return (q(u) + q(v) - q(u ^ v) + 2 * ((u >> 2) & v & 3).bit_count()) % 4


def graph_columns(meta):
    """Count raw physical supports after decoding a saved graph, not the LP chart."""
    A = matrix(meta["graph_code"])
    assert all(not (r >> j & 1) for j, r in enumerate(A))
    F = meta["graph_to_physical_frames"]
    for f, signs in zip(F, meta["generator_lift_sign_tables"]):
        assert sorted(f) == list(range(16))
        for u, v in product(range(16), repeat=2):
            assert f[u ^ v] == f[u] ^ f[v]
            assert (1j ** local_phase(u, v) * signs[u ^ v] ==
                    signs[u] * signs[v] * 1j ** local_phase(f[u], f[v]))

    ga, gb, ha, hb, base, adj = meta["twist"]
    assert F[0][ga + 4 * ha] == F[1][gb + 4 * hb] == 8
    ea, eb = meta["generator_lift_sign_tables"]
    assert ea[ga + 4 * ha] * eb[gb + 4 * hb] == (-1) ** (adj // 2)
    g = ga + 256 * gb
    h = ha + 256 * hb
    q = np.zeros_like(S)
    for j, r in enumerate(A):
        q ^= ((S >> j) & 1) * (POP[S & (r >> (j + 1) << (j + 1))] & 1)

    shifts = [[s for j, s in enumerate(meta["shift_basis"]) if k >> j & 1] for k in range(8)]
    shifts = [int(np.bitwise_xor.reduce(bits, initial=0, dtype=np.int64)) for bits in shifts]
    assert len(set(shifts)) == 8
    canon = q[P ^ g]
    for s in shifts:
        exp = ((ga & ha).bit_count() + (gb & hb).bit_count() + adj +
               2 * (POP[P & h] + q + canon + POP[S & (base ^ s)] +
                    POP[(P ^ g) & (base ^ s)])) % 4
        assert (exp == 3).all()

    ax = sum(((POP[S & r] & 1) << j) for j, r in enumerate(A))
    logz = sum(((POP[S & s] & 1) << j) for j, s in enumerate(meta["shift_basis"]))
    rows = {}
    for k, s in enumerate(shifts):
        dest = ax ^ s
        symbol = [np.take(F[j // 4], ((S >> (2*j)) & 3) + 4 * ((dest >> (2*j)) & 3))
                  for j in range(8)]
        weight = sum((p != 0).astype(int) for p in symbol)
        labs = sum(((p & 3) << (2*j)) + ((p >> 2) << (16 + 2*j))
                   for j, p in enumerate(symbol))
        supp = sum((p != 0).astype(int) << j for j, p in enumerate(symbol))
        dd = [symbol[i] ^ symbol[i+2] for i in (0, 1, 4, 5)]
        on_h = np.logical_or.reduce([np.logical_and.reduce([d == v for d in dd]) for v in (0, 8)])
        for j in range(8):
            member = logz == j
            mask = (weight == 4) & member
            low = member & (weight > 0) & (weight < 4)
            rows[k + 8*j] = (dict(zip(labs[mask].tolist(), supp[mask].tolist())),
                             int(low.sum()), int((mask & on_h).sum()))
    return rows


def counts(rows, atom):
    assert len(atom) == 8 and len(set(atom)) == 8 and 0 in atom
    assert all(u ^ v in atom and not (((u & 7) & (v >> 3)) ^
                   ((v & 7) & (u >> 3))).bit_count() % 2 for u, v in product(atom, repeat=2))
    assert all(not rows[j][1] for j in atom)
    sites = {}
    for u in atom:
        sites.update(rows[u][0])
    assert len(sites) == sum(len(rows[u][0]) for u in atom)
    return sites


def orbit_map():
    # Generate the 48 local maps by binary transvections, independent of frames().
    generated = {tuple(range(16))}
    pending = list(generated)
    while pending:
        f = pending.pop()
        for a in range(1, 16):
            if sp(a, 8):
                continue
            h = tuple(v ^ (a if sp(v, a) else 0) for v in f)
            if h not in generated:
                generated.add(h)
                pending.append(h)
    assert len(generated) == 48

    @lru_cache(None)
    def half_orbit(w):
        points = set()
        for f in generated:
            x = tuple(f[i] for i in w)
            points.update(x[r:] + x[:r] for r in range(4))
        return min(points), len(points)

    def orbit(k):
        w = tuple(((k >> (2*i)) & 3) + 4 * ((k >> (16 + 2*i)) & 3) for i in range(8))
        x, y = w[:4], w[4:]
        a, d = half_orbit(x)
        b, e = half_orbit(y)
        c, f = half_orbit(x[::-1])
        g, h = half_orbit(y[::-1])
        assert (d, e) == (f, h)
        orbit = {(a, b), (b, a), (c, g), (g, c)}
        return min(orbit), len(orbit) * d * e

    return orbit


def main():
    assert __debug__
    direct_projection()
    base = json.loads((HERE / "primal.json").read_text())
    rows = graph_columns(base["chart"])
    orbit = orbit_map()
    for mode, rec in base["solutions"].items():
        wsum = Counter()
        cuts = Counter()
        for atom, w in rec["atoms"]:
            w = Fraction(w)
            if mode != "hard18":
                assert all(not rows[j][2] for j in atom)
            for lab, cut in counts(rows, atom).items():
                wsum[lab] += w
                cuts[cut] += w
        assert sorted(wsum) == rec["physical_exception_labels"]
        assert max(wsum.values()) == Fraction(rec["objective"])
        if mode == "hard24-H":
            assert len(cuts) == 8 and set(cuts.values()) == {3}
            assert all(cuts[255 ^ cut] == value for cut, value in cuts.items())
            assert not cuts[15] and not cuts[240]
            closure = sum(dict(orbit(lab) for lab in wsum).values())
            assert closure > len(wsum)
            print("hard24-H failing physical 4|4 cuts (one side each, original numbering):",
                  sorted("".join(str(i) for i in sorted([0, 4, 2, 6, 1, 3, 7, 5][j]
                          for j in range(8) if cut >> j & 1)) for cut in cuts if cut & 1))
            print("hard24-H size of true-group orbit closure", closure)
        print(mode, "independent physical exception count", len(wsum), "A4", sum(wsum.values()))

    twirl = json.loads((HERE / "twirled.json").read_text())
    rows = {k: graph_columns(v) for k, v in twirl["charts"].items()}
    denom = {}
    load = Counter()
    for k, atom, w in twirl["atoms"]:
        assert all(not rows[k][j][2] for j in atom)
        for lab in counts(rows[k], atom):
            rep, size = orbit(lab)
            assert denom.setdefault(rep, size) == size
            load[rep] += Fraction(w)
    answer = max(w / denom[r] for r, w in load.items())
    assert answer == Fraction(twirl["t"])
    assert (len(load), sum(denom.values()), sum(load.values())) == (38, 506112, Fraction(150047, 4845))
    print("Independent transported moments: max", answer, "A4", sum(load.values()),
          "occupied orbits", len(load), "labels", sum(denom.values()))


if __name__ == "__main__":
    main()
