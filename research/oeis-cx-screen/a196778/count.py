import gmpy2, sys, random, math
from gmpy2 import mpz, is_prime
def count(n, stop=False):
    c=0; N=mpz(4)**n
    for k in range(1,n):
        K=mpz(4)**k
        for v in (N+K-1, N-K+1, N-K-1):
            if is_prime(v,2):
                c+=1
                if stop: return c
    return c
ns=[int(x) for x in sys.argv[1:]]
for n in ns:
    print(n, count(n), flush=True)
