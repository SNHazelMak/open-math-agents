"""For even L, factor the cofactor den/R^2 and compare to H=g/b1 and F=gam/b1."""
from math import gcd
from fractions import Fraction as F
from check_R import conts, m0

def analyze(prefix, b, L=None):
    # prefix = b1..b_{L-2}, b = b_{L-1}
    if L is None:
        L = len(prefix) + 2
    inner = prefix + [b]
    al, ga = conts(inner)
    A, g = al[-1], ga[-1]
    ap, gm = al[-2], ga[-2]
    p = 1
    for x in prefix:
        p *= x
    b1 = prefix[0]
    F2 = gm // b1
    H = g // b1
    G = gcd(gm, p)
    R = gm // G
    Psi = ap * g + 2 * p
    rho = F(ap * Psi, g * gm * gm)
    den = rho.denominator
    print(f"inner {inner} q-check", end=" ")
    if (2 * ap * g) % p:
        print("q not int")
        return
    q = 2 * ap * g // p
    t = 2 * b * ap * gm // p
    print(f"t={t} q={q}")
    print(f"  F={F2} H={H} R={R} den={den} den/R^2={den // (R*R)} m0={m0(den)}")
    print(f"  gcd(H, den)={gcd(H, den)} gcd(F2, den)={gcd(F2, den)} gcd(b1, den)={gcd(b1, den)}")
    # part of H coprime to 2p
    # surviving H: H / gcd(H, ap*Psi)
    print(f"  H/gcd(H,num)={H // gcd(H, ap*Psi)} F/gcd(F,num)={F2 // gcd(F2, ap*Psi)}")

if __name__ == "__main__":
    analyze([2, 2, 5, 5], 5)
    analyze([2, 2, 5, 5], 8)
    analyze([3, 3, 3, 4], 5)
    analyze([2, 2, 2, 2], 2)
    analyze([1, 1, 1, 1], 1)
    analyze([4, 4, 4, 4], 4)
    analyze([2, 3, 3, 4], 4)
    # L=4 tight
    analyze([2, 2], 2, L=4)
    analyze([5, 5], 5, L=4)
    analyze([1, 1], 1, L=4)
