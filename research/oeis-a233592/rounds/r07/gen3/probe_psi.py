"""Is phi/theta always an integer along Blazys orbits of sqrt(k)?"""
from math import isqrt, gcd
from fractions import Fraction as F

def orbit_psi(k, steps=20):
    phi, th = F(0), F(1)
    out = []
    for i in range(steps):
        psi = phi / th
        out.append(psi)
        d = phi.denominator * th.denominator // gcd(phi.denominator, th.denominator)
        n1 = int(phi * d)
        n2 = int(th * d)
        s = isqrt(n2 * n2 * k)
        # exact floor: verify n2^2 * k is not a square issue; isqrt is floor
        w = (n1 + s) // d
        # correction if (n1+s) was computed with s = floor(n2 sqrt k), OK
        E = th * th * k - (phi - w) ** 2
        if E == 0:
            break
        phi, th = -w * (phi - w) / E, w * th / E
        if th == 0:
            break
    return out

def main():
    bad = []
    den_stats = {}
    for k in range(2, 2000):
        a = isqrt(k)
        if a * a == k:
            continue
        ps = orbit_psi(k, 15)
        for i, psi in enumerate(ps):
            if psi.denominator != 1:
                bad.append((k, i, psi))
                den_stats[psi.denominator] = den_stats.get(psi.denominator, 0) + 1
                break
    print("failures", len(bad))
    print("first", bad[:12])
    # denominator histogram of first failure
    tops = sorted(den_stats.items(), key=lambda kv: -kv[1])[:15]
    print("den hist", tops)

if __name__ == "__main__":
    main()
