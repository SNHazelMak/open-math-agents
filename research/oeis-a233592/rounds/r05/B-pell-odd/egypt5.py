# L = 5, pure Diophantine part (no orbit): Egyptian equation f/z = 1/b1+1/b2+1/b3+1/(b1 b3), with the
# first-digit window b1 > (z+f) sqrt(u) (NB13) and b1 <= b2 <= b3. For each solution test:
#   floor-a: a = floor(j sqrt u) <= b1 - 1 (automatic from window) ;
#   Pell (C4 iv): N5 = a^2 w5^2 - u f^2 b1^2 w^2 > 0 and N5 | 4 u f^2 b1^2 w^2 ;
#   orbit: the actual first digits of sqrt(j^2 u) are (a, b1, b2, b3).
# usage: py -X utf8 egypt5.py U F ZMAX
from math import isqrt, gcd
import sys
from scan_odd import orbit

U, F, ZMAX = map(int, sys.argv[1:4])
nsol = 0; npell = 0; norb = 0; ex = []
for z in range(1, ZMAX + 1):
    j = z + F
    lo = isqrt(j * j * U) + 1          # b1 > j sqrt u  <=> b1 >= floor(j sqrt u)+1
    b1 = lo
    while True:
        # need F/z > 1/b1 strictly and F/z <= 3/b1 + 1/b1^2
        if F * b1 * b1 > z * (3 * b1 + 1):
            break
        m = F * b1 - z
        if m > 0:
            # b3 = z b2 (b1+1) / (m b2 - z b1) ; need m b2 > z b1 and b3 >= b2
            b2 = max(b1, z * b1 // m + 1)
            while True:
                den = m * b2 - z * b1
                if den <= 0:
                    b2 += 1; continue
                num = z * b2 * (b1 + 1)
                if num < b2 * den:
                    break
                if num % den == 0:
                    b3 = num // den
                    nsol += 1
                    a = isqrt(j * j * U)
                    w = b2 * b3 + b2 + b3
                    w5 = b1 * b2 + b1 * b3 + b2 * b3 + b2
                    assert F * b1 * b2 * b3 == z * w5
                    N5 = a * a * w5 * w5 - U * F * F * b1 * b1 * w * w
                    pell = N5 > 0 and (4 * U * F * F * b1 * b1 * w * w) % N5 == 0
                    if pell: npell += 1
                    ob = [o[0] for o in orbit(j * j * U, 4)]
                    orb = ob == [a, b1, b2, b3]
                    if orb: norb += 1
                    if pell or orb or len(ex) < 5:
                        ex.append((z, j, a, b1, b2, b3, 'N5>0' if N5 > 0 else 'N5<=0', pell, orb, ob))
                b2 += 1
        b1 += 1
print('U', U, 'F', F, 'ZMAX', ZMAX, 'Egyptian+window solutions', nsol, 'with Pell', npell, 'orbit-consistent', norb)
for e in ex[:40]:
    print(e)
