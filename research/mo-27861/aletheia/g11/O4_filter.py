"""O4 stage-2 filter (pure arithmetic on recorded invariants).

Input: O4_check3_p*.out rows "n i s inv(Z) inv(G^ab) nilpotent" for the stage-1
survivors.  Let {K, L} be a 2-cycle of O4 Theorem A (Z(K) cyclic of prime-power
order, of order p^2, or of order pq) with a member G of order n <= 511 whose
partner Aut(G) has order s > 511.  Write Z = Z(G), h = |Hom(G^ab, Z)|,
o = |Out G| = s|Z|/n, and m = p if G is nilpotent with Z a p-group (then both
members are p-groups and Gaschuetz gives |Z(Aut G)| >= p s/n), else m = 1.
Always |Z(Aut G)| <= |Aut_c G| <= h and |Out(Aut G)| = n|Z(Aut G)|/s.

 G = K: Z cyclic of order p^a or of order p^2, o a p-power, h >= m s/n; or
        |Z| = pq, o a {p,q}-number, h >= s/n.
 G = L: c = |Z(Aut G)| = |Z(K)| satisfies c <= h, c >= m s/n, n c/s an integer,
        and either c = p^a, Z a p-group, o and nc/s p-powers; or c = pq (p < q),
        q | |Z|, Z a {p,q}-group, o and nc/s {p,q}-numbers.
(Proof: O4_gen.md, section 5.)  Writes O4_stage2.txt with surviving rows.
"""
from collections import Counter
from math import gcd
from pathlib import Path

here = Path(__file__).resolve().parent


def primes(m):
    out, d = [], 2
    while d * d <= m:
        if m % d == 0:
            out.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        out.append(m)
    return out


def ppart(m, ps):
    r = 1
    for p in ps:
        while m % p == 0:
            m //= p
            r *= p
    return r


rows = []
done = 0
for f in sorted(here.glob("O4_check3_p*.out")):
    for line in f.read_text().splitlines():
        if line.startswith("#"):
            done += "DONE" in line
            continue
        n, i, s, zi, ai, nil = line.split()
        rows.append((int(n), int(i), int(s), [int(x) for x in zi.split(",")],
                     [int(x) for x in ai.split(",")], nil == "true"))
assert done == 3, "check3 incomplete"

keep = []
for n, i, s, zi, ai, nil in rows:
    z = 1
    for x in zi:
        z *= x
    if (s * z) % n:
        continue
    o = s * z // n
    hinv = [gcd(a, b) for a in ai for b in zi]
    h = 1
    for x in hinv:
        h *= x
    pz = primes(z)
    roles = []
    m = 1
    if len(pz) == 1 and nil:
        m = pz[0]  # Gaschuetz factor, both members are p-groups
    # G = K
    if len(pz) == 1:
        p = pz[0]
        if (len(zi) == 1 or z == p * p) and ppart(o, [p]) == o and h * n >= s * m:
            roles.append("K")
    if len(pz) == 2 and z == pz[0] * pz[1] and ppart(o, pz) == o and h * n >= s:
        roles.append("Kpq")
    # G = L, |Z(K)| = c with c <= h, c * n >= s * m, n * c / s an integer that is a
    # pi-number, where pi = {p} or {p, q}
    if len(pz) == 1:
        p = pz[0]
        if ppart(o, [p]) == o:
            for a in range(1, 40):
                c = p ** a
                if c > h:
                    break
                if c * n >= s * m and (c * n) % s == 0 and ppart(c * n // s, [p]) == c * n // s:
                    roles.append("La" if a != 2 else "La/Lb")
    for q in pz:
        for p in range(2, q):
            if not all(p % d for d in range(2, p)):
                continue
            if not set(pz) <= {p, q}:
                continue
            c = p * q
            if c <= h and c * n >= s and (c * n) % s == 0 and ppart(o, [p, q]) == o \
                    and ppart(c * n // s, [p, q]) == c * n // s:
                roles.append("Lpq")
    if roles:
        keep.append((n, i, s, sorted(set(roles))))

print("stage-2 input rows:", len(rows), "survivors:", len(keep))
print("by order:", sorted(Counter(r[0] for r in keep).items()))
print("by role:", sorted(Counter(",".join(r[3]) for r in keep).items()))
with (here / "O4_stage2.txt").open("w", encoding="ascii", newline="\n") as f:
    for n, i, s, roles in keep:
        print(n, i, s, ",".join(roles), file=f)
