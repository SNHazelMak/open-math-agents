import sys, time, gmpy2
from gmpy2 import iroot, is_square, is_prime
from sympy import divisors
w = sys.argv[1]; t0 = time.time()
if w == "415350":  # x^3+1 = (x-k) y^3, 0<k<x
    K = int(sys.argv[2])
    for k in range(1, K):
        for d in divisors(k**3 + 1):
            x = k + d
            num = x**3 + 1
            if num % d: continue
            r, ex = iroot(num // d, 3)
            if ex and r > 0:
                print("SOL x=%d y=%d k=%d" % (x, r, k), flush=True)
    print("done", time.time() - t0)
elif w == "406938":  # a^b+b^c+c^a = d^e, all distinct >1
    A = int(sys.argv[2])
    for a in range(2, A):
        for b in range(2, A):
            for c in range(2, A):
                if len({a, b, c}) < 3: continue
                s = gmpy2.mpz(a)**b + gmpy2.mpz(b)**c + gmpy2.mpz(c)**a
                for e in range(2, 64):
                    r, ex = iroot(s, e)
                    if r < 2: break
                    if ex and len({a, b, c, int(r), e}) == 5:
                        print("SOL", a, b, c, int(r), e, flush=True)
    print("done", time.time() - t0)
elif w == "26720":  # a+b^m = b+c^n = c+a^l, odd distinct primes
    P = [p for p in range(3, int(sys.argv[2])) if is_prime(p)]
    E = range(2, 12)
    vals = {}
    for b in P:
        for m in E:
            pass
    # a + b^m = b + c^n  and  b + c^n = c + a^l
    for a in P:
        for l in E:
            Al = a**l
            for c in P:
                if c == a: continue
                T = c + Al          # common value
                # need b + c^n = T and a + b^m = T
                for n in E:
                    b = T - c**n
                    if b < 3: break
                    if b in (a, c) or not is_prime(b): continue
                    for m in E:
                        if a + b**m == T:
                            print("SOL a=%d b=%d c=%d l=%d m=%d n=%d" % (a, b, c, l, m, n), flush=True)
    print("done", time.time() - t0)
elif w == "514297":  # x^4+3y^4 = z^4+t^4
    N = int(sys.argv[2])
    sums = {}
    for z in range(1, N):
        z4 = z**4
        for t in range(z, N):
            sums.setdefault(z4 + t**4, []).append((z, t))
    for x in range(1, N):
        for y in range(1, N):
            v = x**4 + 3*y**4
            if v in sums:
                print("SOL", x, y, sums[v], flush=True)
    print("done", time.time() - t0)
elif w == "16887":  # x^4+y^4+1 = z^2
    N = int(sys.argv[2])
    for x in range(1, N):
        x4 = x**4 + 1
        for y in range(x, N):
            if is_square(x4 + y**4):
                print("SOL", x, y, flush=True)
    print("done", time.time() - t0)
elif w == "3336724":  # k^4+1 composite with 3^(k^4) = 1 mod k^4+1
    K = int(sys.argv[2])
    for k in range(1, K):
        n = gmpy2.mpz(k)**4 + 1
        if gmpy2.powmod(3, n - 1, n) == 1 and not is_prime(n):
            print("SOL k=%d" % k, flush=True)
    print("done", time.time() - t0)
