"""Extend the certificate to arbitrary centres, still for two-cycles."""
from collections import Counter
from math import gcd, prod
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
old = here.parent / "g11"
graph = here.parents[1] / "search" / "out"


def lines(path):
    for line in path.read_text().splitlines():
        if line and not line.startswith("#"):
            yield line.split()


base = {}
for part in range(2):
    for i, s, c, e, tag, value in lines(here / f"O4r2_check{part}.out"):
        base[int(i)] = tag
assert len(base) == 221

sources = {}
for p, exponents in [(2, range(2, 9)), (3, range(2, 6)), (5, [2, 3]), (7, [2, 3])]:
    for k in exponents:
        n = p**k
        ids = set()
        for path in graph.glob(f"ag_{n}_*.txt"):
            for m, i, tag, s, *_ in lines(path):
                i, s = int(i), int(s)
                assert int(m) == n and i not in ids
                ids.add(i)
                if tag == "cyc":
                    continue
                assert tag in ("ok", "big") and s > 0
                rest = s
                while rest % p == 0:
                    rest //= p
                if rest == 1:
                    assert p == 2, (n, i, s)
                    if s > 511:
                        sources[n, i] = s
        assert ids == set(range(1, int((graph / f"nr_{n}.txt").read_text()) + 1))
print("odd noncyclic with p-power Aut: none; binary sources:", sorted(Counter(n for n, i in sources).items()))

counts, work = Counter(), {}
unseen = set(sources)
for part in range(3):
    for n, i, s, z, ab, nil in lines(old / f"O4_check3_p{part}.out"):
        n, i, s = int(n), int(i), int(s)
        if (n, i) not in sources:
            continue
        assert sources[n, i] == s and nil == "true"
        unseen.remove((n, i))
        z = list(map(int, z.split(",")))
        ab = list(map(int, ab.split(",")))
        h = prod(gcd(x, y) for x in z for y in ab)
        a = max(z).bit_length() - 1
        k = n.bit_length() - 1
        r = (s.bit_length() - n.bit_length() + 1 + a - 1) // a
        if h * n < 2 * s:
            reason = "hom"
        elif prod(z) == n:
            reason = "abelian"
        elif max(z) == 2:
            reason = "elementary"
        elif max(z) > max(ab):
            reason = "exponent"
        elif n == 256 and i in base and base[i] != "role":
            reason = "base"
        elif min(2*r, 3*(r-1)) + a - 1 > k - 2:
            reason = "rank"
        else:
            reason = "GAP"
            work[n, i] = s, max(z)
        counts[n, reason] += 1
for n, i in unseen:
    counts[n, "recheck hom"] += 1
    work[n, i] = sources[n, i], 0
print("partition:", sorted(counts.items()))
assert sum(counts.values()) == len(sources)
payload = "".join(f"{n} {i} {s} {e}\n" for (n, i), (s, e) in sorted(work.items()))
target = here / "O4r2_extra.txt"
if "--audit" not in sys.argv:
    target.write_bytes(payload.encode("ascii"))
    sys.exit()

assert target.read_text() == payload
decisions = {}
for part in range(2):
    path = here / f"O4r2_check{part+2}.out"
    assert path.read_text().strip().endswith("# DONE")
    for n, i, s, c, e, tag, value in lines(path):
        n, i, s, c, e, value = map(int, (n, i, s, c, e, value))
        assert i % 2 == part and (n, i) not in decisions
        s0, e0 = work[n, i]
        assert s == s0
        if e0 == 0:
            assert tag == "hom" and value * n < 2 * s
        elif tag == "abelian":
            assert c == s
        elif tag == "exp":
            assert e != e0
        elif tag == "outer":
            assert c * n < 2 * s
        elif tag == "I":
            assert n % value != 0
        else:
            assert tag == "aut" and value != n
        decisions[n, i] = tag
assert set(decisions) == set(work)
print("extra decisions:", sorted(Counter((n, t) for (n, i), t in decisions.items()).items()))
print("unrestricted survivors: []")
