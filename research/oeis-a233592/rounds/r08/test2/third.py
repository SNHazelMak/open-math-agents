"""Exact exponent-three generator, using the two simultaneous divisors."""
from math import gcd, isqrt
import sys


def check(F, cap):
    count = residues = products = ordered = 0
    for z in range(2, cap+1):
        D = (z**3+2*z*z-2*z-2-F)//(1+F*z)
        H = z*z+2*z-1
        for h in range(z if z>=4 else 1, isqrt(2*D+5//z)+1):
            if h*h*z>=2*D*z+5:
                continue
            if F==0 and (z%2 or h%2):
                continue
            K = (h*(z*z-1)+z+F)//(1+F*z)
            g = gcd(K,D)
            B = K//g
            Y = h*z*H+1+F*z
            maxs = (z*D-1)//B
            count += 1
            # u + 2s is positive, <= 4s, and congruent to g*Y mod B.
            r = (g*Y-1)%B+1
            if r > 4*maxs:
                continue
            X = z*K-(z*z-1)//(1+F*z)
            J = h*H+z+2+F
            assert X*J==K*Y+2
            residues += 1
            for value in range(r, 4*maxs+1, B):
                us = (g*Y-value)//B
                delta = value**2-8*us
                if delta < 0:
                    continue
                root = isqrt(delta)
                if root**2 != delta:
                    continue
                for sign in ({0} if not root else {-1,1}):
                    s, rem = divmod(value+sign*root,4)
                    if rem or not 1<=s<=maxs:
                        continue
                    m = B*s
                    p, rem = divmod((value-2*s)*B,2)
                    if rem or not 3<=p<=m:
                        continue
                    assert 2*(p+1)*(m+1)==X*J
                    products += 1
                    v, rem = divmod(s*(D//g)*X, m+1)
                    if rem or not m<=v<=D*h:
                        continue
                    ordered += 1
                    print('ordered', F, z, h, p, m, v, D*h)
    print(F, cap, count, residues, products, ordered, flush=True)


if __name__ == '__main__':
    for F in (0,1):
        check(F, int(sys.argv[1]))
