"""Verify the literal data printed in proof.md. No downloaded code is executed."""

import json
import re
import sys
from itertools import combinations
from pathlib import Path
from zipfile import ZipFile

from check_baseline import check_trial, control15


HERE = Path(__file__).resolve().parent
EDGES = list(combinations(range(16), 2))
SITES = (0, 4, 2, 6, 1, 3, 7, 5)


def emit_graphs():
    """Optional provenance step: convert the older graph format to adjacency masks."""
    sys.path.insert(0, str(HERE.parent / "twisted-44-nogo-96644ba6" / "L3"))
    import transport_verify_r1 as archive

    cases = {(c,): s for c, s in archive.SINGLES.items()} | archive.PAIRS
    for bad, code in cases.items():
        rows = archive.matrix(code)
        mask = sum(((rows[i] >> j) & 1) << t for t, (i, j) in enumerate(EDGES))
        ga, gb, ha, hb, v, s = archive.twist(rows, archive.graph_phases(rows), 3)
        print(",".join(bad), f"{mask:030x}", v, ga, gb, ha, hb, s)


def rows_from_document(text, name):
    match = re.search(rf"<!-- {name} -->\n```text\n(.*?)\n```", text, re.S)
    if not match:
        raise ValueError(f"Missing data: {name}")
    return [l.split() for l in match[1].splitlines()]


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            p = x.bit_length()
            if p not in pivots:
                pivots[p] = x
                break
            x ^= pivots[p]
    return len(pivots)


def orbit(cut):
    names = []
    for _ in range(4):
        half = cut if 0 in cut else set(SITES) - cut
        names.append("".join(str(s) for s in sorted(half)))
        cut = {SITES[(i & 4) + (i + 1) % 4] for i, site in enumerate(SITES) if site in cut}
    return min(names)


def check_graphs(records):
    failures = []
    assert len(records) == 12
    for name, mask, *fields in records:
        v, ga, gb, ha, hb, s = map(int, fields)
        assert len(mask) == 30 and 0 <= v < 65536 and s in (0, 2)
        assert 1 <= ga <= 3 and 1 <= gb <= 3 and 0 <= ha <= 3 and 0 <= hb <= 3
        edges = int(mask, 16)
        A = [0] * 16
        for t, (i, j) in enumerate(EDGES):
            if (edges >> t) & 1:
                A[i] |= 1 << j
                A[j] |= 1 << i
        g, h = ga | (gb << 8), ha | (hb << 8)
        spin = s + ((ga & ha).bit_count() % 2) + ((gb & hb).bit_count() % 2)
        f = bytearray(65536)
        for x in range(1, 65536):
            bit = x & -x
            i = bit.bit_length() - 1
            f[x] = f[x ^ bit] ^ ((v >> i) & 1) ^ ((x & A[i]).bit_count() % 2)
        for x in range(65536):
            y = ((x & 0x3f3f) << 2) | ((x & 0xc0c0) >> 6)
            assert (spin + 2 * ((h & y).bit_count() + f[x] - f[y ^ g])) % 4 == 3
        expected = set(name.split(","))
        failed = set()
        for k in range(1, 5):
            for cut in combinations(SITES, k):
                bits = [2 * SITES.index(site) + j for site in cut for j in (0, 1)]
                outside = 65535 ^ sum(1 << i for i in bits)
                flat = rank(A[i] & outside for i in bits) == 2 * k
                if k < 4:
                    assert flat
                else:
                    label = orbit(set(cut))
                    assert flat == (label not in expected)
                    if not flat:
                        failed.add(label)
        assert failed == expected
        failures.append(failed)
    universe = sorted({orbit(set(c)) for c in combinations(SITES, 4)})
    essential = set("0123 0124 0126 0127 0135 0147 0235 0236".split())
    cores = [essential | {"0134", "0367"}, essential | {"0136", "0145"}]
    assert len(universe) == 13
    for k in range(14):
        for subset in combinations(universe, k):
            used = set(subset)
            assert all(used & f for f in failures) == any(c <= used for c in cores)
    print("12 printed graphs: all characters, all size 1-4 cuts and all 8192 orbit subsets pass.")


def main():
    text = (HERE / "proof.md").read_text(encoding="utf-8")
    cert = []
    for fam, *fields in rows_from_document(text, "certificate15"):
        a, b, c, m, j, weight = map(int, fields)
        assert fam in ("O", "T")
        cert.append([fam == "T", a, b, c, m, [j], [1], weight])
    control15(json.dumps(cert))
    data = rows_from_document(text, "trial84")
    assert len(data) == 1
    trial = " ".join(data[0])
    with ZipFile(HERE / "ame15-3-v2-verification.zip") as z:
        assert list(map(int, data[0])) == list(map(int, z.read("scan/c8_4.trial").split()))
    check_trial(8, 4, trial)
    check_graphs(rows_from_document(text, "sector12"))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    if sys.argv[1:] == ["--emit-graphs"]:
        emit_graphs()
    else:
        main()
