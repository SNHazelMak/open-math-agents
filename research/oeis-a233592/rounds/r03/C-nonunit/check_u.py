"""For every recorded n>=2 unit-branch solution, compare u with b1(b1+2)."""
import ast, pathlib
from math import gcd, isqrt

def sqfree_part(n):
    # return (c, u) with n = c*c*u, u squarefree
    c = 1
    u = 1
    x = n
    p = 2
    while p * p <= x:
        if x % p == 0:
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            c *= p ** (e // 2)
            if e % 2:
                u *= p
        p = 3 if p == 2 else p + 2
    if x > 1:
        u *= x
    return c, u

root = pathlib.Path(r"research/oeis-a233592/rounds/r01/B-chain")
rows = []
for f in sorted(root.glob("bs_L*.txt")):
    for line in f.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line.startswith("("):
            continue
        word, q, n, a0 = ast.literal_eval(line)
        if n < 2:
            continue
        D = q * (q + 4)
        c, u = sqfree_part(D)
        b1 = word[0]
        cap = b1 * (b1 + 2)
        rows.append((u <= cap, f.name, word, q, n, a0, c, u, cap, a0 / b1))

rows.sort(key=lambda r: (r[0], r[9]))
print("total", len(rows), "u<=cap", sum(1 for r in rows if r[0]))
print("smallest a0/b1:")
for r in sorted(rows, key=lambda r: r[9])[:8]:
    print(" ", r[1], r[2], "q", r[3], "n", r[4], "a0", r[5], "u", r[7], "cap", r[8], "ratio", r[9])
print("u closest to cap (u/cap):")
for r in sorted(rows, key=lambda r: r[7] / r[8])[:8]:
    print(" ", r[1], r[2], "q", r[3], "n", r[4], "u", r[7], "cap", r[8], "u/cap", r[7] / r[8])
