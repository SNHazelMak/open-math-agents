"""O4 census extraction (orders <= 511).

Writes O4_all.txt with rows "n i s": every non-cyclic group G with Z(G) != 1,
|G| = n <= 511, whose automorphism group has order s > 511.  A member of order
<= 511 of a 2-cycle with partner of order <= 511 is already excluded by the
census (no plain Aut-cycle with all members of order <= 511), so these rows are
the only candidates for the computational corollary of O4.  Also reports how
many have s/n a power of a prime dividing n (the shape forced in Thm A(i)).
"""
from collections import Counter
from pathlib import Path

here = Path(__file__).resolve().parent
census = here.parents[1] / "search" / "out"


def prime_power(m):
    """Return (p, j) if m = p^j with j >= 1, else None."""
    if m < 2:
        return None
    p = 2
    while p * p <= m and m % p:
        p += 1
    if m % p:
        p = m
    j = 0
    while m % p == 0:
        m //= p
        j += 1
    return (p, j) if m == 1 else None


rows = {}
for path in census.glob("ag_*_*.txt"):
    order = int(path.stem.split("_")[1])
    if order > 511:
        continue
    for line in path.read_text().splitlines():
        n, i, flag, s, target, index, zaut = line.split()
        key = int(n), int(i)
        value = flag, int(s)
        previous = rows.setdefault(key, value)
        assert key[0] == order and previous == value

expected = {(n, i) for n in range(1, 512)
            for i in range(1, 1 + int((census / f"nr_{n}.txt").read_text()))}
assert rows.keys() == expected, "census incomplete"

keep = []
big = []
for (n, i), (flag, s) in sorted(rows.items()):
    if flag in {"cyc", "zl"}:
        continue
    assert flag in {"ok", "big"} and s > 0
    if s <= 511:
        continue
    big.append((n, i, s))
    if s % n:
        continue
    pj = prime_power(s // n)
    if pj and n % pj[0] == 0:
        keep.append((n, i, s, pj[0], pj[1]))

print("census rows:", len(rows), "with |Aut| > 511 (non-cyclic, Z != 1):", len(big))
print("of these with |Aut|/n a power of a prime dividing n:", len(keep))
c = Counter(r[0] for r in keep)
print("by order:", sorted(c.items()))
with (here / "O4_all.txt").open("w", encoding="ascii", newline="\n") as f:
    for row in big:
        print(*row, file=f)
