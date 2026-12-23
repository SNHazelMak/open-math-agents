"""Enumerate the finite nonunit fibres of C8. Run python -B fibres.py 100."""
from collections import Counter
from math import gcd
from sys import argv
from flint import fmpz


def divisors(n):
    result = [1]
    for p, e in fmpz(n).factor():
        block = result.copy()
        for _ in range(e):
            block = [x*int(p) for x in block]
            result.extend(block)
    return result


def candidates(J, D, s, c, divisors_C):
    a = (J*J-2)*J*s
    b = (J*J-2)*(J*J+D)+J*J+D
    for gamma in divisors_C:
        if c*gamma <= J:
            continue
        d = gcd(gamma, a)
        if b % d:
            continue
        period = gamma//d
        first = -(b//d)*pow(a//d, -1, period) % period
        for r in range(first or period, (c*gamma-1)//J+1, period):
            z = J*(J+s*r)+D
            if (z*z-J*J) % gamma == 0:
                yield r


def search(bound):
    count = Counter()
    for J in range(2, bound):
        for D in range(1, J+1):
            factors = None
            for c in divisors(gcd(J*J-1, D)):
                u, l = (J*J-1)//c, D//c
                if gcd(u, l) > 1 or J*l >= bound:
                    continue
                for s in divisors(u+l):
                    if not J*l < s <= bound:
                        continue
                    count["shapes"] += 1
                    w = (u+l)//s
                    if factors is None:
                        factors = divisors(abs(J*J*(J*J-2)**2-(J*J+D)**2))
                    for r in set(candidates(J, D, s, c, factors)):
                        B = J+s*r
                        H = J*w+r*u
                        if gcd(H, w) != 1 or w >= H:
                            continue
                        z = J*B+D
                        g = z-1
                        K = B*H-w
                        t, rem = divmod(K*s, l)
                        if rem or (t+g)*D != g*g-(J-B)**2:
                            continue
                        G = gcd(K, z*z-J*J)
                        if s*G <= l*z:
                            continue
                        count["contacts"] += 1
                        Q = t+g+2
                        B0 = Q*J-B
                        for y in range(s*G*H//(l*z*(H+1))+1, (s*G-1)//(l*z)+1):
                            d = (K//G)*y
                            h = t-d*z
                            if d < H:
                                continue
                            A0, rem = divmod(h*B0+d*J, t)
                            assert not rem
                            if A0 % 2 == 0 or A0 <= 1:
                                continue
                            count["rows"] += 1
                            for v in range(H, min(d, (t-1)//h-1)+1, H):
                                m, rem = divmod(v*(A0-1), B0-A0-v*(A0-1)) if B0-A0 > v*(A0-1) else (0, 1)
                                if rem or not 3 <= m <= v:
                                    continue
                                count["m"] += 1
                                p, rem = divmod(A0+1, 2*(m+1))
                                if not rem and 3 <= p-1 <= m:
                                    count["words"] += 1
                                    print("survivor", (p-1, m, v, d, t), t+g)
    print(bound, count)


if __name__ == "__main__":
    search(int(argv[1]))
