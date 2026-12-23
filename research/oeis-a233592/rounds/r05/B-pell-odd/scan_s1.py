# Exact scan, genuine orbits of sqrt(j^2 u): test the necessary condition (S1) of the odd distinguished branch,
#   z := j P_{L-1} / A_{L-1} is an integer (A-global C4 / NB13),
# for all odd L in 5..LMAX with (L-2)^2 > u (NB13: u < (L-2)^2 is necessary), j in [J0, J1].
# Also counts the j for which the real defect f = j - z is >= 1 (inequality part only).
# usage: py -X utf8 scan_s1.py U J0 J1 LMAX
from math import isqrt, gcd
import sys

def main():
    U, J0, J1, LMAX = map(int, sys.argv[1:5])
    Ls = [L for L in range(5, LMAX + 1, 2) if (L - 2) ** 2 > U]
    nsteps = max(Ls) - 1 if Ls else 0
    s1 = {L: [] for L in Ls}
    fge1 = {L: 0 for L in Ls}
    for j in range(J0, J1 + 1):
        k = j * j * U
        # orbit x = (p + s sqrt k)/d
        p, s, d = 0, 1, 1
        A, B = 1, 0
        P = 1
        for i in range(nsteps):
            m = isqrt(s * s * k)
            b = (p + m) // d
            A, B = A * b + B, A * b
            P *= b
            n = i + 1          # now A = A_n, P = P_n
            L = n + 1
            if L in s1:
                jp = j * P
                if jp % A == 0:
                    s1[L].append(j)
                if j * (A - P) >= A:  # f_real = j(A-P)/A >= 1
                    fge1[L] += 1
            e = p - b * d
            den = s * s * k - e * e
            p2, s2, d2 = -b * d * e, b * d * s, den
            g = gcd(gcd(p2, s2), d2)
            p, s, d = p2 // g, s2 // g, d2 // g
    print('U', U, 'j-range', J0, J1, 'S1 hits', {L: s1[L][:20] for L in Ls},
          'counts', {L: len(s1[L]) for L in Ls}, 'f_real>=1 counts', fge1, flush=True)

if __name__ == '__main__':
    main()
