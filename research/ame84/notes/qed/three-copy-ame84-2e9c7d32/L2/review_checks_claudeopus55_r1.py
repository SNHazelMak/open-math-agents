"""Exact referee checks; --sources also retrieves the four public arXiv files."""

from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
from math import comb
from pathlib import Path
import subprocess
import sys
from zipfile import ZipFile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def source_checks():
    source = "https://arxiv.org/"
    for route, file, marker in (
        ("abs/2612.37243v1", "pandya-2612.37243v1-abs.html", b"ame15-3-v2-verification.zip"),
        ("html/2612.37243v1", "pandya-2612.37243v1.html", b"Positivity of the two families"),
        ("pdf/2612.37243v1", "pandya-2612.37243v1.pdf", b"%PDF-"),
        ("src/2612.37243v1/anc/ame15-3-v2-verification.zip", "ame15-3-v2-verification.zip", b"PK\x03\x04"),
    ):
        data = subprocess.check_output(["curl.exe", "-fsSL", "--max-time", "30", source + route])
        archived = (ROOT / file).read_bytes()
        assert marker in data and marker in archived
        if file.endswith((".zip", ".pdf")):
            assert data == archived
        print(f"source {file}: {len(data)} bytes, sha256={sha256(data).hexdigest()}, archived-identical={data == archived}")
    with ZipFile(ROOT / "ame15-3-v2-verification.zip") as archive:
        trial = archive.read("scan/c8_4.trial").decode().split()
        assert len(trial) == 4
        print("archived c8_4 integers:", *trial)


def orbit_checks():
    families = defaultdict(set)
    checked = 0
    for letters in combinations_with_replacement(range(6), 8):
        counts = tuple(letters.count(i) for i in range(6))
        even, odd = tuple(sorted(counts[:3])), tuple(sorted(counts[3:]))
        key = tuple(x for half in sorted((even, odd), key=lambda t: (sum(t), t)) for x in half)
        exponents = families[key]
        top = max(even), max(odd)
        assert (sum(top) >= 4) == any(a + b >= 4 for a in even for b in odd)
        for a in even:
            for b in odd:
                if a + b < 4:
                    continue
                checked += 1
                e = 8 - a - b + min(sum(even) - a + b, sum(odd) + a - b)
                assert e == min(8 + sum(even) - 2 * top[0], 8 + sum(odd) - 2 * top[1])
                exponents.add(e)
    assert len(families) == 57 and all(len(es) <= 1 for es in families.values())
    free = sorted(k for k, es in families.items() if not es)
    assert free == [(0, 0, 0, 2, 3, 3), (0, 1, 1, 2, 2, 2), (1, 1, 1, 1, 2, 2)]
    print(f"57 orbits, 54 fixed, 3 free; {checked} admissible even/odd choices across 1287 histograms")
    print("free:", free)

    supported = [4 ** max(0, 2 * k - 8) for k in range(9)]
    precise = []
    for k, value in enumerate(supported):
        precise.append(value - sum(comb(k, j) * a for j, a in enumerate(precise)))
    weights = [comb(8, k) * a for k, a in enumerate(precise)]
    assert weights == [1, 0, 0, 0, 0, 840, 4620, 21000, 39075]
    print("Pauli weights from recursive subset inversion:", weights)


def rank_mod7(rows):
    matrix = [[v % 7 for v in row] for row in rows]
    i = 0
    for j in range(len(matrix[0])):
        pivot = next((v for v in range(i, len(matrix)) if matrix[v][j]), None)
        if pivot is None:
            continue
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        unit = pow(matrix[i][j], -1, 7)
        for v in range(i + 1, len(matrix)):
            if (factor := matrix[v][j] * unit % 7):
                matrix[v] = [(x - factor * y) % 7 for x, y in zip(matrix[v], matrix[i])]
        i += 1
    return i


def reed_solomon_checks():
    points = [tuple(pow(x, j, 7) for j in range(4)) for x in range(7)] + [(0, 0, 0, 1)]
    for cut in combinations(points, 4):
        assert rank_mod7(cut) == 4
    print("AME(8,7) extended RS: all 70 four-column projections have rank four")

    letters = ((0, 1, 2), (1, 2, 0), (2, 0, 1), (1, 0, 2), (2, 1, 0), (0, 2, 1))

    def moment(word):
        rows = []
        for letter, point in zip(word, points):
            for src, dst in enumerate(letters[letter]):
                row = [0] * 24
                row[4 * src:4 * src + 4] = point
                row[12 + 4 * dst:16 + 4 * dst] = [-x for x in point]
                rows.append(row)
        rank = rank_mod7(rows)
        return rank, Fraction(7) ** (12 - rank)

    a, b = (1, 2, 3, 3, 4, 4, 5, 5), (1, 2, 3, 3, 4, 5, 4, 5)
    ar, av = moment(a)
    br, bv = moment(b)
    assert sorted(a) == sorted(b) and (ar, br) == (20, 18) and av != bv
    print(f"unsymmetrized RS counterexample: {a} -> rank {ar}, moment {av}; "
          f"{b} -> rank {br}, moment {bv}")


def psd_chart_checks():
    # Use the separate baseline's row expansion only; the point variations and
    # LDL elimination below are not part of the submitted scripts.
    sys.path.insert(0, str(ROOT))
    import check_baseline as cb

    n, d = 8, 4
    orbits = cb.orbits(n)
    exps = {h: cb.fixed_exponent(n, h) for h in orbits}
    free = [h for h, exp in exps.items() if exp is None]
    with ZipFile(ROOT / "ame15-3-v2-verification.zip") as archive:
        scale, *assigned = map(int, archive.read("scan/c8_4.trial").split())
    values = {h: d ** (n - e) for h, e in exps.items() if e is not None}
    values.update((h, Fraction(x, scale)) for h, x in zip(free, assigned))

    def family(partial):
        expand = cb.expand_degree(n, d, partial)
        for m in range(n + 1):
            for c in range((n - m) // 2 + 1):
                for b in range(n - m - 2 * c + 1):
                    a = n - m - 2 * c - b
                    if partial:
                        v = [{j: 1} for j in range((b + c) % 2, m + 1, 2)]
                    else:
                        sign = (-1) ** (b + c)
                        v = [{j: 1, m - j: sign} for j in range(m // 2 + 1)
                             if (m - 2 * j) % 3 == 0 and (2 * j < m or sign == 1)]
                    if v:
                        yield [[expand(cb.raw(a, b, c, m, vi, vj)) for vj in v] for vi in v]

    def rank_if_psd(matrix):
        a = [r[:] for r in matrix]
        assert all(a[i][j] == a[j][i] for i in range(len(a)) for j in range(i))
        rank = 0
        for i in range(len(a)):
            pivot = a[i][i]
            if pivot < 0 or (not pivot and any(a[i][i + 1:])):
                return None
            if pivot:
                rank += 1
                for j in range(i + 1, len(a)):
                    for k in range(i + 1, len(a)):
                        a[j][k] -= a[j][i] * a[i][k] / pivot
        return rank

    one = Fraction(1, 10 ** 6)
    for partial in (False, True):
        ranks = [0] * 7
        failures = [0] * 7
        count = 0
        for block in family(partial):
            count += 1
            baseline = [[sum((v * values[h] for h, v in terms.items()), Fraction())
                         for terms in row] for row in block]
            for t in range(7):
                if t == 0:
                    matrix = baseline
                else:
                    coordinate, sign = (t - 1) // 2, 1 if t % 2 else -1
                    matrix = [[baseline[i][j] + sign * one * terms.get(free[coordinate], 0)
                               for j, terms in enumerate(row)] for i, row in enumerate(block)]
                rk = rank_if_psd(matrix)
                if rk is None:
                    failures[t] += 1
                else:
                    ranks[t] += rk
        assert (count, ranks[0], failures[0]) == ((83, 82, 0) if partial else (51, 54, 0))
        print(f"{'transposed' if partial else 'ordinary'}: baseline and +/- coordinate probes "
              f"at {one}: failures {failures}, ranks {ranks}")
        assert not any(failures)


if __name__ == "__main__":
    if "--sources" in sys.argv:
        source_checks()
    else:
        orbit_checks()
        reed_solomon_checks()
        psd_chart_checks()
