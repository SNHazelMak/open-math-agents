"""Independent exact Appendix A check at the Claude round-one point."""

from ast import literal_eval
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb, gcd
from pathlib import Path
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
SCALE = 10**20
N = 8
B = N + 1
UNITS = tuple(B**j for j in range(6))
FREE = ((0, 0, 0, 2, 3, 3), (0, 1, 1, 2, 2, 2), (1, 1, 1, 1, 2, 2))
TRIAL = (
    Fraction(2822917476241547, 762939453125000),
    Fraction(376712317267753, 152587890625000),
    Fraction(823984012041813, 6103515625000000),
)


def canonical(h):
    halves = (tuple(sorted(h[:3])), tuple(sorted(h[3:])))
    a, b = sorted(halves, key=lambda t: (sum(t), t))
    return a + b


@lru_cache(None)
def orbit(packed):
    return canonical(tuple(packed // u % B for u in UNITS))


def copy_deletion(h):
    # Use arbitrary choices for the distinguished even and odd letter.
    values = set()
    for e in h[:3]:
        for s in h[3:]:
            k = N - e - s
            q = sum(h[:3]) - e + s
            if k <= N // 2:
                values.add(4 ** (N - k - min(q, N - q)))
    assert len(values) <= 1
    return next(iter(values), None)


def get_values():
    halves = list(combinations_with_replacement(range(N + 1), 3))
    by_total = [[h for h in halves if sum(h) == k] for k in range(N + 1)]
    keys = sorted(
        {canonical(a + b) for k in range(N + 1) for a in by_total[k] for b in by_total[N - k]},
        key=lambda h: (sum(h[:3]), h),
    )
    fixed = {h: copy_deletion(h) for h in keys}
    free = tuple(h for h, v in fixed.items() if v is None)
    assert len(keys) == 57 and free == FREE
    with ZipFile(HERE.parent / "ame15-3-v2-verification.zip") as archive:
        scale, *assigned = map(int, archive.read("scan/c8_4.trial").split())
    assert scale == SCALE and tuple(Fraction(t, scale) for t in assigned) == TRIAL
    return {h: (SCALE * fixed[h] if h not in free else assigned[free.index(h)]) for h in keys}


def forms(transposed):
    if transposed:
        return (
            (5, -1, -1, 5, -1, -1),
            (3, 1, 1, -3, -1, -1),
            (0, 1, 1, 0, 1, 1),
            (0, -1, 1, 0, 1, -1),
            (0, 1, -1, 0, 1, -1),
            (0, -1, -1, 0, 1, 1),
        ), ((0,) * 6,) * 6
    return (
        (1, 1, 1, 1, 1, 1),
        (1, 1, 1, -1, -1, -1),
        (1, 1, 1, 0, 0, 0),
        (0, 0, 0, 1, 1, 1),
        (0, 0, 0, 1, 1, 1),
        (1, 1, 1, 0, 0, 0),
    ), (
        (0,) * 6,
        (0,) * 6,
        (0, 1, 2, 0, 0, 0),
        (0, 0, 0, 0, 1, 2),
        (0, 0, 0, 0, 2, 1),
        (0, 2, 1, 0, 0, 0),
    )


def block_function(transposed, values):
    coef, phase = forms(transposed)
    terms = [tuple((u, p, c) for u, p, c in zip(UNITS, ps, cs) if c) for cs, ps in zip(coef, phase)]

    @lru_cache(None)
    def moment(exponents):
        # Repeated local row substitution. Store omega powers modulo 3,
        # and reduce modulo 1 + omega + omega**2 only after contraction.
        p = {(0, 0): 1}
        for count, row in zip(exponents, terms):
            for _ in range(count):
                q = defaultdict(int)
                for (key, power), weight in p.items():
                    if weight:
                        for dx, dp, v in row:
                            q[key + dx, (power + dp) % 3] += weight * v
                p = q

        result = [0] * 3
        derivatives = [[0] * 3 for _ in FREE]
        for (key, phase_), weight in p.items():
            h = orbit(key)
            result[phase_] += values[h] * weight
            if h in FREE:
                derivatives[FREE.index(h)][phase_] += weight
        return [result, *derivatives]

    def entry(a, b, c, m, i, j):
        # For each y of weight j, use a representative with its ones
        # last; then [t^i] (A + Ct)^(m-j) (B + Dt)^j counts all x.
        acc = [[0, 0, 0] for _ in range(4)]
        for q in range(max(0, i + j - m), min(i, j) + 1):
            count = comb(m, j) * comb(m - j, i - q) * comb(j, q)
            for v in range(c + 1):
                exponents = (a, b, m - j - i + q + c - v, j - q + v, i - q + v, q + c - v)
                for target, row in zip(acc, moment(exponents)):
                    for k, x in enumerate(row):
                        target[k] += (-1)**v * comb(c, v) * count * x
        # Reality at the orbit-coefficient level also holds on the full span.
        assert all(p[1] == p[2] for p in acc)
        return tuple(p[0] - p[2] for p in acc)

    return entry


def psd_rank(H):
    """Integer Schur complements, removing common positive factors at each step."""
    assert H == list(map(list, zip(*H)))
    rank = 0
    while H:
        if any(H[i][i] < 0 for i in range(len(H))):
            return None
        i = next((i for i in range(len(H)) if H[i][i]), None)
        if i is None:
            return None if any(map(any, H)) else rank
        p = H[i][i]
        ids = [j for j in range(len(H)) if j != i]
        H = [[p * H[j][k] - H[j][i] * H[i][k] for k in ids] for j in ids]
        g = gcd(*(x for row in H for x in row))
        if g:
            H = [[x // g for x in row] for row in H]
        rank += 1
    return rank


def compression(H, basis):
    return [[sum(x * H[i][j] * y for i, x in v.items() for j, y in w.items()) for w in basis]
            for v in basis]


def run_family(transposed, values, submitted):
    entry = block_function(transposed, values)
    blocks = dim = rank = full = full_dim = singular = zeros = 0
    usage = [0] * len(FREE)
    rejected = [False] * 4
    # Coordinates are in units of SCALE. The six unit-scaled axial probes
    # use epsilon=10^-6 exactly. Their convex hull contains a neighbourhood.
    bad = [[0, 0, 0], [10 * SCALE, TRIAL[1] * SCALE, TRIAL[2] * SCALE],
           [TRIAL[0] * SCALE, -5 * SCALE, TRIAL[2] * SCALE],
           [TRIAL[0] * SCALE, TRIAL[1] * SCALE, -SCALE]]
    for m in range(N + 1):
        for c in range((N - m) // 2 + 1):
            for b in range(N - m - 2 * c + 1):
                a = N - m - 2 * c - b
                M = [[entry(a, b, c, m, i, j) for j in range(m + 1)] for i in range(m + 1)]
                G = [[x[0] for x in row] for row in M]
                assert psd_rank(G) is not None
                full += 1
                full_dim += len(G)
                if transposed:
                    basis = [{j: 1} for j in range((b + c) % 2, m + 1, 2)]
                else:
                    sign = (-1)**(b + c)
                    basis = [{j: 1, m - j: sign} if 2 * j != m else {j: 2}
                             for j in range(m // 2 + 1)
                             if (m - 2 * j) % 3 == 0 and (2 * j != m or sign == 1)]
                if not basis:
                    continue
                H = compression(G, basis)
                r = psd_rank(H)
                assert r is not None
                blocks += 1
                dim += len(H)
                rank += r
                singular += r < len(H)
                zeros += r == 0
                if transposed and (a, b, c, m) == (0, 0, 2, 4):
                    assert r == 0 and len(H) == 3
                rec = submitted.pop((transposed, (a, b, c, m)))
                assert rec == (len(H), r, [[Fraction(x, SCALE) for x in row] for row in H], basis)
                Ds = [compression([[x[t] for x in row] for row in M], basis) for t in range(1, 4)]
                for t, D in enumerate(Ds):
                    usage[t] += sum(x != 0 for row in D for x in row)
                    for shift in (-10**14, 10**14):
                        assert psd_rank([[x + shift * y for x, y in zip(h, d)] for h, d in zip(H, D)]) == r
                for q, probe in enumerate(bad):
                    change = [int(f) - values[k] for f, k in zip(probe, FREE)]
                    T = [[x + sum(D[i][j] * z for D, z in zip(Ds, change)) for j, x in enumerate(row)]
                         for i, row in enumerate(H)]
                    rejected[q] |= psd_rank(T) is None
    label = "transposed" if transposed else "ordinary"
    print(f"{label}: restricted {blocks}/{dim}/{rank} (count/dimension/rank); full {full}/{full_dim}, all PSD")
    print(f"  {singular} singular matrices, {zeros} zero matrices; free coefficients occur in {usage} entries")
    print(f"  rejected [zero, F1=10, F2=-5, F3=-1]: {rejected}")
    assert (blocks, dim, rank) == ((83, 149, 82) if transposed else (51, 54, 54))
    assert (singular, zeros, usage) == ((35, 16, [220, 220, 202]) if transposed else (0, 0, [54, 50, 46]))
    assert (full, full_dim) == (95, 295) and all(rejected)


if __name__ == "__main__":
    matrices = {}
    with (HERE / "verify_claudeopus55_r1_blocks.txt").open() as f:
        next(f)
        for line in f:
            transposed, shape, dim, rank, mat, basis = literal_eval(line)
            matrices[transposed, shape] = (dim, rank, [list(map(Fraction, row)) for row in mat], basis)
    values = get_values()
    print("54 fixed, 3 free; trial values agree with the archive in canonical enumeration order")
    for family in (False, True):
        run_family(family, values, matrices)
    assert not matrices
    print("All 134 submitted matrices agree entrywise; all six exact axial perturbations feasible.")
