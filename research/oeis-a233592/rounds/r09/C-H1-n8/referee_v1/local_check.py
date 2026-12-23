"""Finite exact sanity check of the local tests, independently of author scripts."""
from itertools import product
from math import gcd
from audit import local, smooth


def brute(N, h, g, e, z):
    for p in (2,3,5):
        # A solution with v_p(sigma) <= v_p(2zN) is necessary for k.
        # This modulus fixes that valuation, q,t divisibility and k divisibility.
        modulus = p*smooth(2*z*N*h*h,p)
        zpart = smooth(z,p)
        for s in range(modulus):
            sig = g*s+e
            if (2*N*g*s)%zpart or (2*N*sig)%zpart:
                continue
            if N*(N*sig+2*z)%smooth(sig*h*h,p) == 0:
                break
        else:
            return False
    return True


count = 0
for args in product(range(1,7),repeat=5):
    if gcd(args[0],args[1]) != 1:
        continue
    assert local(*args) == brute(*args), args
    count += 1
print('local tuples',count)
