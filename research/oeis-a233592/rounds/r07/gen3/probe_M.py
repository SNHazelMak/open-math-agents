"""Track M_i = sqrt(k)*(x-y)/(x+y) and several rational companions."""
from math import isqrt, gcd
from fractions import Fraction as F

def run(k, steps=30):
    a = isqrt(k)
    g = k - a * a
    # state A x^2 = B x + C
    A, B, C = g, 2 * a * a, a * a
    gg = gcd(gcd(A, B), C)
    A, B, C = A // gg, B // gg, C // gg
    rows = []
    for i in range(steps):
        tau = F(B, A)
        nu = F(C, A)
        # M = sqrt(k) * (x-y)/(x+y) = sqrt(k) * (x+x')/(x-x')
        # x+x' = tau, x-x' = sqrt(Delta)/A, Delta=B^2+4AC
        # (x-y)=x+x'=tau, (x+y)=x-x'=sqrt(Delta)/A
        # M = sqrt(k) * tau * A / sqrt(Delta)
        # Delta should be square * k, M = tau * A * sqrt(k) / sqrt(Delta) = tau * A / m if Delta=m^2 k
        D = B * B + 4 * A * C
        # M^2 = k * tau^2 * A^2 / D = k * B^2 / (A^2) * A^2 / D = k B^2 / D
        M2 = F(k * B * B, D)
        rho = tau / nu if nu else None
        Q = tau * tau / nu if nu else None
        rows.append((i, tau, nu, rho, Q, M2))
        # step
        w = (B + isqrt(D)) // (2 * A)
        A2 = C + B * w - A * w * w
        B2 = w * (2 * A * w - B)
        C2 = A * w * w
        g2 = gcd(gcd(abs(A2), abs(B2)), abs(C2))
        A, B, C = A2 // g2, B2 // g2, C2 // g2
        if A <= 0:
            break
    return rows

def main():
    # M2 ?<= a^2
    viol = []
    for k in range(2, 800):
        a = isqrt(k)
        if a * a == k:
            continue
        for i, tau, nu, rho, Q, M2 in run(k, 20):
            if M2 > a * a:
                viol.append((k, i, M2, a * a))
                break
    print("M2>a^2 violations", len(viol), "first", viol[:8])

    # print a few orbits of (rho, Q den, tau den)
    for k in (7, 13, 19, 45):
        print("---", k)
        for row in run(k, 8):
            i, tau, nu, rho, Q, M2 = row
            print(i, "tau", tau, "nu", nu, "rho", rho, "Q", Q, "M2", M2)

if __name__ == "__main__":
    main()
