"""Independent support-rank, circle, and projected-Hessian checks in the graph frame.

Only the archived graph decoder and witness records are shared with the submission.
"""

import sys
from collections import defaultdict
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "twisted-44-nogo-96644ba6" / "L3"))
import transport_verify_r1 as archive


ORDER = (0, 4, 2, 6, 1, 3, 7, 5)
TESTS = ("0123", "0124", "0126", "0127", "0134", "0135", "0136", "0145",
         "0147", "0235", "0236", "0367")
E = set(archive.SINGLES)
I0 = E | {"0134", "0367"}
I1 = E | {"0136", "0145"}
N = 1 << 16


def parity(n):
    return n.bit_count() % 2


def side(c):
    q = sum(3 << (2 * ORDER.index(int(p))) for p in c)
    return q | (q << 16)


def herm(a, b):
    return a, b, (a & b).bit_count() % 4


def mul(p, q):
    a, b, c = p
    x, z, k = q
    return a ^ x, b ^ z, (c + k + 2 * parity(b & x)) % 4


def label(p):
    return p[0] | (p[1] << 16)


def herm_label(n):
    return herm(n & 0xFFFF, n >> 16)


def anti(p, q):
    return parity((p[0] & q[1]) ^ (p[1] & q[0]))


def roll_half(m):
    return ((m << 2) | (m >> 6)) & 255


def orbit_classes(twist):
    raw = {a | (b << 16): herm(a, b) for a, b in product(range(256), repeat=2)}
    classes = {}
    killed = 0
    for key, start in raw.items():
        if start is None:
            continue
        orbit = [start]
        p = start
        while True:
            a, b, k = p
            a, b = roll_half(a), roll_half(b)
            k = (k + 2 * anti((a, b), twist)) % 4
            p = (a, b, k)
            if label(p) == key:
                break
            orbit.append(p)
        for member in orbit:
            raw[label(member)] = None
        if p == start:
            classes[key] = tuple(orbit)
        else:
            assert (p[2] - start[2]) % 4 == 2
            killed += 1
    assert len(classes) == 8192 and killed == 8264
    return classes


def restrictions(stabilizers, c):
    complement = side(c) ^ 0xFFFFFFFF
    lookup = {g & complement: g for g in stabilizers}
    assert len(lookup) == N
    return complement, lookup


def hit_rows(memberships, restrictions_):
    complement, lookup = restrictions_
    output = {}
    for n, key in memberships.items():
        r = n ^ lookup[n & complement]
        if anti(herm_label(n), herm_label(r)):
            assert r not in output
            output[r] = key
    return output


def expect_real(p, gam, signs):
    a, b, k = p
    if b != gam[a] or k % 2:
        return 0
    return signs[a] * (1 if k == 0 else -1)


def exact_circle(stabilizers, classes):
    P = (0xAA, 0, 0)
    n = label(P)
    assert classes[n] == (P,) and n not in stabilizers
    parts = {}
    for c in (*TESTS, "0246"):
        m = side(c)
        own = [g for g in stabilizers if g and not (g & ~m)]
        shifted = [g ^ n for g in stabilizers if not ((g ^ n) & ~m)]
        A = sum(not anti(herm_label(g), P) for g in own)
        B = len(own) - A
        C = sum(anti(herm_label(r), P) for r in shifted)
        parts[c] = (A, B, C)
    assert parts["0127"] == (15, 0, 0)
    assert parts["0136"] == parts["0145"] == (0, 0, 1)
    assert all(not any(parts[c]) for c in set(parts) - {"0127", "0136", "0145"})
    print("0127 exact circle: e_C^2 = A + B*cos(2t)^2 + C*sin(2t)^2;", parts)


def projected_hessian(classes, gam, signs, extra, rows_by_cut, tables):
    # A zero Jacobian row itself annihilates the image; its Hessian requires no projection matrix.
    certs = {}
    for c in sorted(tables):
        complement, lookup = tables[c]
        coeff = defaultdict(lambda: [0, 0, 0])
        for i, j in product(range(2), repeat=2):
            for p, r in product(classes[extra[i]], classes[extra[j]]):
                pr = label(p) ^ label(r)
                q = herm_label(pr ^ lookup[pr & complement])
                if label(q) in rows_by_cut[c]:
                    continue
                val = (2 * expect_real(mul(mul(p, q), r), gam, signs)
                       - expect_real(mul(q, mul(p, r)), gam, signs)
                       - expect_real(mul(mul(p, r), q), gam, signs))
                coeff[label(q)][i + j] += val
        for q, vals in sorted(coeff.items()):
            if any(vals):
                certs.setdefault(tuple(vals), (c, hex(q)))
    print("0235 Hessian on exact zero rows, (u^2,uv,v^2) -> first cut/row:", certs)
    assert certs[(8, 0, 0)] == ("0134", "0x70e000d")
    assert certs[(0, 0, -8)] == ("0134", "0x5040606")
    print("0235: subtraction of the two zero-Jacobian rows gives projected Hessian 8*(u^2+v^2)")


def check(bad, record):
    graph = archive.matrix(record)
    q = archive.graph_phases(graph)
    ga, _, ha, _, v, _ = archive.twist(graph, q, 3)
    gam = [0] * N
    for u in range(1, N):
        low = u & -u
        gam[u] = gam[u ^ low] ^ graph[low.bit_length() - 1]
    stabilizers = [u | (g << 16) for u, g in enumerate(gam)]
    signs = [1 - 2 * (q[u] ^ parity(v & u)) for u in range(N)]
    classes = orbit_classes((ga, ha))
    members = {label(p): k for k, cl in classes.items() for p in cl}
    sats = sorted(set(TESTS) - set(bad))
    tables = {c: restrictions(stabilizers, c) for c in [*sats, "0246"]}
    rows = {c: hit_rows(members, tables[c]) for c in tables}
    assert not rows["0246"]
    hit = {c: set(rows[c].values()) for c in sats}
    all_hit = set().union(*hit.values())
    gauge = set(classes) - all_hit
    assert len(gauge) == 15
    hit_bits = {c: sum(1 << i for i, k in enumerate(classes) if k in hit[c]) for c in sats}
    total = sum(1 << i for i, k in enumerate(classes) if k in all_hit)
    minimal = []
    for size in range(1, len(sats) + 1):
        for cuts in combinations(sats, size):
            ss = set(cuts)
            if any(m <= ss for m in minimal):
                continue
            n = 0
            for c in cuts:
                n |= hit_bits[c]
            if n == total:
                minimal.append(ss)
    parts = [set(classes) - set().union(*(hit[c] for c in I if c in hit)) for I in (I0, I1)]
    print(" ".join(bad), "rank", len(all_hit), "first rigid size/count",
          min(map(len, minimal)), len(minimal), "I0/I1 nullity", *(len(x) for x in parts))
    assert min(map(len, minimal)) == 4
    if bad == ("0127",):
        exact_circle(stabilizers, classes)
    if bad == ("0235",):
        extra = sorted(parts[0] - gauge)
        assert len(extra) == 2
        print("0235 extra orbit representatives (X, Z, phase):", [classes[k] for k in extra])
        projected_hessian(classes, gam, signs, extra, rows,
                          {c: tables[c] for c in sorted(I0 - set(bad))})


if __name__ == "__main__":
    for failure, code in ({(c,): v for c, v in archive.SINGLES.items()} | archive.PAIRS).items():
        check(failure, code)
