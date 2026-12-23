"""Middle-digit valuation only when z is a positive integer < H."""
from fractions import Fraction as F
import random

def vp_int(n, p):
    n = abs(int(n))
    if n == 0:
        return 99
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v

def build(digits):
    X, Y, P, Q = 1, 0, 1, 1
    p = 1
    for d in digits:
        X, Y = X * d + Y, X * d
        P, Q = P * d + Q, P * d
        p *= d
    return X, Y, P, Q, p

def expr_val(digits, H, s, B, prime):
    X, Y, P, Q, p = build(digits)
    z = H * p // P
    # matrix S quantity
    Sm = s * P + Q
    W = s * X + Y
    # lam = H (B + X/P)
    # expr = lam (lam Sm + 2z) / Sm
    # valuation of this rational at prime
    # lam = H (B P + X) / P
    num_lam = H * (B * P + X)
    den_lam = P
    # expr = num_lam/den_lam * (num_lam/den_lam * Sm + 2z) / Sm
    # = num_lam * (num_lam * Sm + 2z * den_lam) / (den_lam^2 * Sm)
    num = num_lam * (num_lam * Sm + 2 * z * den_lam)
    den = den_lam * den_lam * Sm
    return vp_int(num, prime) - vp_int(den, prime), z

def main():
    random.seed(3)
    for n in (3, 5, 7):
        checked = fails = 0
        ex = []
        for trial in range(2000):
            prime = random.choice([3, 5, 7])
            mid = n // 2
            digs = []
            base = random.randint(1, 5)
            for i in range(n):
                if i == mid:
                    digs.append(prime ** random.randint(1, 3) * random.randint(1, 2))
                else:
                    base = base + random.randint(0, 3)
                    digs.append(base)
            # force increasing-ish already
            X, Y, P, Q, p = build(digs)
            g = gcd(P, p)
            # H multiple of P/gcd so z integer; also try small extra factors
            H0 = P // g
            for mult in (1, 2, prime):
                H = H0 * mult
                if P == 0 or (H * p) % P != 0:
                    continue
                z = H * p // P
                if not (0 < z < H):
                    continue
                vm = vp_int(digs[mid], prime)
                vz = vp_int(z, prime)
                if vm <= vz:
                    continue
                s = digs[-1] + random.randint(0, 3)
                val, _ = expr_val(digs, H, s, 0, prime)
                checked += 1
                if val > -2:
                    fails += 1
                    if len(ex) < 3:
                        ex.append((digs, H, z, val, vm, vz))
        print("n", n, "checked", checked, "fails", fails, ex)

def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)

if __name__ == "__main__":
    main()
