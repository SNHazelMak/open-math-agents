"""Small starting digits remaining in the payment inequality; exact arithmetic only."""
from math import gcd, isqrt
import sys


def check(k, odd, lengths, H):
    a = isqrt(k)
    if 2*a*a % (k-a*a) == 0:
        return 0
    # Partial quotients are (X+Y*sqrt(k))/D.
    X, Y, D = 0, 1, 1
    P, Q, T = 1, 1, 1
    start = 1 if odd else 2
    for i in range(start+max(lengths)):
        b = (X+isqrt(k*Y*Y))//D
        if i >= start:
            P, Q, T = b*P+Q, b*P, T*b
            n = i-start+1
            if n in lengths:
                assert H*T % P, (k, n, odd)
            if n == max(lengths):
                break
            # Any further increment of H-H*T/P is strictly below H/b.
            if H*(P-T)*b+H*(max(lengths)-n)*P <= P*b:
                break
        R = X-b*D
        X, Y, D = -b*D*R, b*D*Y, k*Y*Y-R*R
        assert D > 0
        g = gcd(X,Y,D)
        X, Y, D = X//g, Y//g, D//g
    return 1


if __name__ == '__main__':
    odd_count = even_count = 0
    if sys.argv[1:] == ['semiprime']:
        for u in range(2, 81):
            if any(u % (p*p) == 0 for p in range(2, isqrt(u)+1)):
                continue
            for j in range(1, 65610//(u*u)+1):
                k = u*j*j
                if k*u**4 >= 65610**2:
                    break
                odd_count += check(k, True, [9], j)
        for a in range(2, 535):
            for k in range(a*a+1, (a+1)**2):
                even_count += check(k, False, [13], a)
        print("extra checks, odd/even L", odd_count, even_count)
        sys.exit()
    for u in range(2, 20**2):
        if any(u % (p*p) == 0 for p in range(2, isqrt(u)+1)):
            continue
        for j in range(1, 1000):
            k = u*j*j
            if k >= 1000**2:
                break
            lengths = [n for n in range(5, 20, 2)
                       if u < n*n and (n == 5 or k < 200**2)]
            if lengths:
                odd_count += check(k, True, lengths, j)
    print("odd L", odd_count, flush=True)
    for a in range(2, 5*8**3):
        if a < 200:
            lengths = [9, 11, 13, 15, 17, 19]
        elif any(a % g == 0 and a < 5*g**3 for g in range(1, 9)):
            lengths = [9]
        else:
            continue
        for k in range(a*a+1, (a+1)**2):
            even_count += check(k, False, lengths, a)
    print("even L", even_count)
