"""For nonintegral candidates, compare identity-forced lambda_2 with q."""
import math
from fractions import Fraction as F

def isqrt(n):
    return int(math.isqrt(n))

def sqfree(n):
    c, u, p = 1, n, 2
    while p * p <= u:
        if u % p == 0:
            e = 0
            while u % p == 0:
                u //= p
                e += 1
            c *= p ** (e // 2)
            if e % 2:
                u *= p
        p += 1 if p == 2 else 2
    return c, u

def gcd3(a,b,c):
    return math.gcd(math.gcd(abs(a), abs(b)), abs(c))

below = 0
above = 0
examples_below = []
n = 0
for q in range(4, 200, 2):  # even q, the far-gap setting
    N = q * (q + 4)
    c, u = sqfree(N)
    if u == 1 or c < 8:
        continue
    for j in range(1, c):
        if (j * q) % c == 0:
            continue
        # a = floor(j sqrt(u)), w = j(q+2) - c a
        s = isqrt(j * j * u)
        a = s  # since (0 + s)//1
        # confirm
        if (a+1)**2 <= j*j*u:
            a += 1
        if a*a > j*j*u:
            a -= 1
        w = j * (q + 2) - c * a
        if w <= 2 * j:
            continue  # near gap already closed
        n += 1
        lam1 = F(a * c, j)  # = q+2 - w/j
        # first two digits exactly
        # x0 = j sqrt(u), b0 = a
        # x1 = a (a + j sqrt(u)) / g, g = j^2 u - a^2
        g = j*j*u - a*a
        # x1 = (a^2 + a j sqrt(u)) / g = A + B sqrt(u), A=a^2/g, B=a j/g
        # floor
        # use integer form (a*a, a*j, g) reduced
        A, B, C = a*a, a*j, g
        gg = gcd3(A,B,C)
        A,B,C = A//gg, B//gg, C//gg
        if C < 0:
            A,B,C = -A,-B,-C
        s1 = isqrt(B*B*u)
        b1 = (A + s1) // C
        # forced lambda_2 from identity at i=0:
        # lam1 * (lam1 + lam2) = b1 * (q(q+4) - lam1^2)
        S2 = q * (q + 4)
        if lam1 == 0:
            continue
        lam2 = b1 * (S2 - lam1**2) / lam1 - lam1
        if lam2 > q:
            above += 1
        else:
            below += 1
            if len(examples_below) < 6:
                examples_below.append((q, c, u, j, w, str(lam1), b1, str(lam2)))
print("far-gap candidates", n, "lam2>q", above, "lam2<=q", below)
print("below ex", examples_below)
