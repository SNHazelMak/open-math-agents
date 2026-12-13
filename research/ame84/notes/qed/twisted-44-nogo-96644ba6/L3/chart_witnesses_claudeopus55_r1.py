r"""COMPUTER-ASSISTED EXACT: flat-slice witnesses inside the encoded four-dimensional T=-i chart.

Uses the reviewed stabilizer-code model of notes/aletheia/36426e0b-.../model.py (imported, not modified):
psi(y) = E J(y), J(y) = (a, b, i a, c', -c', d, -b, i d), y = (a,b,c',d) Gaussian integers.
For each orbit representative C, the squared cut error is
    f_C = sum_{(a,b) in normalizer(C) \ {0}} <v|logical(a,b)|v>^2 / ||v||^4 ,
a ratio of integers (all expectations are integers for Gaussian-integer v; asserted).
A witness 'flat on S' therefore has numerator exactly 0 on every rep in S.
We also check T psi = -i psi exactly on each witness kept.
"""
import sys
from itertools import product
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
ALE = HERE.parents[2] / "aletheia" / "36426e0b-0034-4477-afa5-8711502fdc9b"
sys.path.insert(0, str(ALE))
from model import coeffs, normalizer, logical  # noqa: E402
from frame import sym  # noqa: E402

REPS = ['0246', '0123', '0124', '0126', '0127', '0134', '0135', '0136', '0145', '0147', '0235', '0236', '0367']
ORBIT_SIZE = {'0246': 1, '0127': 1, '0235': 1, '0134': 2, '0136': 2, '0145': 2, '0367': 2,
              '0123': 4, '0124': 4, '0126': 4, '0135': 4, '0147': 4, '0236': 4}


def chart(y):
    a, b, c, d = y
    return np.array([a, b, 1j * a, c, -c, d, -b, 1j * d])


LOG = {r: [logical(a, b) for a, b in normalizer(tuple(map(int, r))) if a or b] for r in REPS}


def numerators(v):
    out = {}
    for r in REPS:
        s = 0
        for m in LOG[r]:
            q = np.vdot(v, m @ v)
            assert q.imag == 0 and q.real == int(q.real)
            s += int(q.real) ** 2
        out[r] = s
    return out


def main():
    # cross-check the imported twist `sym` against an independent construction of T = D_0 D_1 P_pi
    from cutsubset_opt_claudeopus55_r1 import T_map, apply_T
    tgt, sign = T_map()
    rng = np.random.default_rng(3)
    x = (rng.integers(-3, 4, 65536) + 1j * rng.integers(-3, 4, 65536)).astype(complex)
    assert np.array_equal(sym(x), apply_T(x, tgt, sign))
    print("exact: imported sym() equals independently built T = D_0 D_1 P_pi on a random Gaussian-integer vector")
    vals = [0, 1, -1, 1j, -1j, 1 + 1j, 1 - 1j, -1 + 1j, -1 - 1j]
    masks = {}
    for y in product(vals, repeat=4):
        if not any(y):
            continue
        v = chart(y)
        nums = numerators(v)
        if nums['0246'] != 0:
            continue
        flat = frozenset(r for r in REPS if nums[r] == 0)
        if flat not in masks:
            masks[flat] = y
    maximal = [m for m in masks if not any(m < m2 for m2 in masks)]
    print(f"distinct flat-sets among chart points flat on 0246: {len(masks)}; maximal: {len(maximal)}")
    for m in sorted(maximal, key=lambda m: -sum(ORBIT_SIZE[r] for r in m)):
        y = masks[m]
        t = coeffs(chart(y))
        assert np.array_equal(sym(t), -1j * t)  # exact: Gaussian-integer arrays
        bad = [r for r in REPS if r not in m]
        print(f"  y={y}: flat cuts {sum(ORBIT_SIZE[r] for r in m)}/35; non-flat reps {bad}; T psi = -i psi exact")
        # independent physical-space check on all 35 cuts: Gaussian-integer Gram matrices (exact in float64)
        assert np.array_equal(t.real, np.rint(t.real)) and np.array_equal(t.imag, np.rint(t.imag))
        nrm = int(np.vdot(t, t).real)
        assert nrm % 256 == 0
        flat_phys = []
        from itertools import combinations
        for C in combinations(range(8), 4):
            if 0 not in C:
                continue
            rest = [j for j in range(8) if j not in C]
            M = t.reshape((4,) * 8).transpose(list(C) + rest).reshape(256, 256)
            G = M @ M.conj().T
            assert np.max(np.abs(G)) < 2 ** 40
            if np.array_equal(G, (nrm // 256) * np.eye(256)):
                flat_phys.append("".join(map(str, C)))
        print(f"    physical Gram check: {len(flat_phys)} of 35 cuts exactly flat; ||psi||^2 = {nrm}")
        assert len(flat_phys) == sum(ORBIT_SIZE[r] for r in m)
        assert all(r in flat_phys for r in m) and not any(r in flat_phys for r in bad)
    # reps that are non-flat for EVERY witness found: each witness forces a certificate to use one of its bad reps
    print("Each witness above lies in the flat slice of V_{-i} and satisfies the L2 equations for all its flat reps;")
    print("so any L3 certificate must use at least one non-flat rep of EACH witness (hitting-set condition).")


if __name__ == "__main__":
    main()
