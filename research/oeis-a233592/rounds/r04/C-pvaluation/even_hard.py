"""Distinguished even-L completions of prefixes with R <= b1."""
from math import gcd
from fractions import Fraction as F
from check_R import conts, m0

def completions(L, prefix, Blast):
    # prefix = b1..b_{L-2}
    assert L % 2 == 0
    al, ga = conts(prefix)
    ap, gm = al[-1], ga[-1]  # these are al_{L-1}? prefix length L-2, al[-1]=al_{L-1}. Yes.
    # WAIT: conts(prefix) with len L-2 gives al index (L-2)+1 = L-1. Yes al' and gam.
    p = 1
    for x in prefix:
        p *= x
    G = gcd(gm, p)
    R = gm // G
    b1 = prefix[0]
    print(f"prefix {prefix} gam={gm} p={p} R={R} T={p//G} b1={b1}")
    lo = prefix[-1]
    found = 0
    for b in range(lo, Blast + 1):
        inner = prefix + [b]
        al2, ga2 = conts(inner)
        A, g = al2[-1], ga2[-1]
        if (2 * b * ap * gm) % p:
            continue
        t = 2 * b * ap * gm // p
        if t < b:
            continue
        if (2 * ap * g) % p:
            continue
        q = 2 * ap * g // p
        if not (b <= t < q):
            continue
        Psi = ap * g + 2 * p
        rho = F(ap * Psi, g * gm * gm)
        den = rho.denominator
        mu = m0(den)
        found += 1
        # cofactor after removing R^2
        cof = den // (R * R)
        print(f"  b={b} t={t} q={q} den={den} m0={mu} cofactor={cof} m0cof={m0(cof)} R={R}")
        if found >= 8:
            break
    if found == 0:
        print("  no distinguished completion in range")

if __name__ == "__main__":
    completions(6, [2, 2, 5, 5], 40)
    completions(6, [2, 3, 3, 4], 40)
    completions(6, [3, 3, 3, 4], 40)
    completions(6, [2, 2, 2, 2], 20)
    completions(8, [2, 2, 2, 2, 2, 2], 12)
    completions(6, [4, 4, 4, 4], 20)
    completions(6, [1, 1, 1, 1], 8)
