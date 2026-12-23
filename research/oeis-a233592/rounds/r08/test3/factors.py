"""Factor analysis of n = num(R) = AF/gcd(AF,CG) over enumerated nodes (exact)."""
import sys, json
from fractions import Fraction as Fr
from math import gcd
from rho2enum import mat

files = sys.argv[1:]
for fn in files:
    recs = json.load(open(fn))
    worstA = worstF = None
    cntA = cntF = 0
    for w, q, Rs in recs:
        pre, t = w[:-1], w[-1]
        A, B, C, D = mat(pre)
        F = t * A + 2 * B; G = t * C + 2 * D
        b1 = w[0]
        n = Fr(Rs).numerator
        assert n == A * F // gcd(A * F, C * G)
        fa = A // gcd(A, C * G)
        ff = F // gcd(F, C * G)
        if b1 >= 2:
            ra = Fr(fa, b1 * b1); rf = Fr(ff, b1 * b1)
            if worstA is None or ra < worstA[0]: worstA = (ra, w, q)
            if worstF is None or rf < worstF[0]: worstF = (rf, w, q)
            cntA += fa <= b1 * b1; cntF += ff <= b1 * b1
    print(fn, 'A-part<=b1^2:', cntA, 'min', worstA, '| F-part<=b1^2:', cntF, 'min', worstF)
