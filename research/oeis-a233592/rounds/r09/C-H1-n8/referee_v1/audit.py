"""Independent exact audit. Run with py -X utf8 audit.py in this folder."""
from collections import Counter
from fractions import Fraction
from math import gcd, lcm, prod
from pathlib import Path
import json
import re


def orbit(a, d):
    # Invert the prefix by a Mobius map (A sqrt(k)+B)/(C sqrt(k)+D).
    k = a*a + d
    A, B, C, D = 1, 0, 0, 1
    digit = 1
    for _ in range(7):
        def ge(x):
            u, v = A-x*C, x*D-B
            return (u >= 0 and v <= 0) or (u >= 0 and u*u*k >= v*v) or (
                u < 0 and v < 0 and u*u*k <= v*v)
        hi = digit*2
        while ge(hi):
            hi *= 2
        while hi > digit+1:
            mid = (digit+hi)//2
            if ge(mid):
                digit = mid
            else:
                hi = mid
        yield digit
        A, B, C, D = digit*C, digit*D, A-digit*C, B-digit*D


def audit_scan():
    total = full = 0
    raw = []
    for file in Path('..').glob('scan8_*.txt'):
        txt = file.read_text().strip()
        assert txt.endswith('z-integral 0 hits []')
        raw.append(tuple(map(int, re.findall(r'\d+', txt))))
    last = 1
    for start, end, count, label, complete, zero in sorted(raw):
        assert start == last+1 and label == 7 and zero == 0
        total += count
        full += complete
        last = end
    print('archived scan totals', last, total, full, flush=True)
    ngood = subset = full7 = 0
    for a in range(2, 20001):
        # Enumerate the divisors of 2a^2 without testing the gaps separately.
        x = a
        factors = Counter({2:1})
        f = 2
        while f*f <= x:
            while x % f == 0:
                factors[f] += 2
                x //= f
            f += 1
        if x > 1:
            factors[x] += 2
        ds = [1]
        for p, exponent in factors.items():
            ds = [t*p**j for t in ds for j in range(exponent+1)]
        ngood += sum(t <= 2*a for t in ds)
        if a > 300 and a not in {1234, 5000, 10000, 20000}:
            continue
        for d in range(1,2*a+1):
            if not (2*a*a) % d:
                continue
            subset += 1
            word = list(orbit(a,d))
            assert word[0] == a and sorted(word) == word
            A, B, C, D = 1, 0, 0, 1
            done = False
            for j, b in enumerate(word):
                A, B, C, D = b*A+B, b*A, b*C+D, b*C
                if 1 <= j <= 5:
                    done |= (a-1)*C*(b+1)**(6-j) < prod(word[:j+1])*b**(6-j)
            assert prod(word) % C
            full7 += not done
        if a == 300:
            print('independent orbit through 300', subset, full7, flush=True)
    assert total == 20000*20001-2-ngood and last == 20000
    print('independent scan counts', total, 'sampled', subset, full7, flush=True)


def smooth(x, base):
    y = x
    while (c := gcd(y, base)) != 1:
        y //= c
    return x//y


def local(N, h, g, e, z):
    Q = z//gcd(z,2*N)
    L = lcm(g,Q)
    # q and t jointly require Q|e. Handle primes of h simultaneously.
    if e % Q or (N*e+2*z) % smooth(gcd(L,2*z*h*h), h):
        return False
    U = gcd(L,e)
    return 2*z*N % (U//smooth(U,h)) == 0


def pdata(word):
    # Start from the last matrix and multiply on the left.
    A,B,C,D = 1,0,0,1
    for j in reversed(word):
        A,B,C,D = j*(A+C),j*(B+D),A,B
    g = gcd(A,C)
    N,h = A//g,C//g
    assert prod(word) % C == 0 and D % h == 0 and h > 1
    z,e = prod(word)//C,D//h
    assert B == N*e+z
    return N,h,g,e,z


def divisor_pairs(A, C):
    ds = [1]
    factors = Counter()
    for x in (A,C):
        j = 2
        while j*j <= x:
            while x % j == 0:
                x //= j
                factors[j] += 1
            j = 3 if j == 2 else j+2
        if x > 1:
            factors[x] += 1
    for p,t in factors.items():
        ds = [d*p**i for d in ds for i in range(t+1)]
    for u in ds:
        yield u,A*C//u


def inner(a, f):
    z = a-f
    def rec(prev, P, p, digits):
        if len(digits) == 3:
            U,A,C = a*p-z*P,z*prev,z*P
            for u,v in divisor_pairs(A,C):
                d,r = divmod(A+u,U)
                if r or d < digits[-1]:
                    continue
                w,r = divmod(C+v,U)
                if not r and w >= d:
                    yield digits+(d,w)
            return
        b = digits[-1] if digits else a
        while True:
            q,t = prev,P
            for _ in range(5-len(digits)):
                q,t = b*t,b*t+q
            if z*t < a*p*b**(5-len(digits)):
                break
            if z*(b*P+prev) < a*p*b:
                yield from rec(b*P,b*P+prev,b*p,digits+(b,))
            b += 1
    yield from rec(1,1,1,())


def log_digit(R, hh):
    # Certified lower endpoint for log R/log hh, unit 0.01.
    T = R**100
    lo,hi = 0,100
    while hi-lo > 1:
        m = (lo+hi)//2
        if hh**m <= T:
            lo = m
        else:
            hi = m
    return lo


def enumerate_cases(amax, fmin, filename):
    words = records = probability = discrete = 0
    hist = Counter()
    logs, survivors = [], set()
    scale = 10**18
    exceptions = []
    pairs = Counter()
    for a in range(fmin+1,amax+1):
        for f in range(fmin,min(a,5)):
            for I in inner(a,f):
                words += 1
                for B in range(a,I[0]+1):
                    word = (a,B)+I
                    records += 1
                    N,h,g,e,z = pdata(word)
                    assert z == a-f
                    hh, T, M = h*h,2*z*N,g*I[-1]+e
                    R = (-N*N)%hh
                    ok = local(N,h,g,e,z)
                    assert R*M > T or T % R or (T//R-e) % g or 4*N*N % R or 2*N*(T//R-e) % z
                    probability += min(scale,scale*T//(M*hh))
                    discrete += min(scale,scale*(T//M)//(hh-1))
                    strict = len(set(word)) == 7
                    hist[f,'records'] += 1
                    if strict:
                        hist[f,'strict'] += 1
                        if f >= 3:
                            exceptions.append(word)
                    if ok:
                        assert strict and M*R > T
                        hist[f,'local'] += 1
                        logs.append(log_digit(R,hh))
                        survivors.add(word)
                        if M > T:
                            hist[f,'crude'] += 1
                    if amax == 8:
                        for i,j in [(0,5),(0,6),(2,6)]:
                            c = gcd(word[i],word[j])
                            if z % c:
                                pairs[i,j,ok] += 1
                                if gcd(c,z) > 1:
                                    pairs['higher',i,j,ok] += 1
    saved = json.loads((Path('..')/filename).read_text())
    if fmin < 4:
        assert survivors == {(r['a'],r['B'],*r['I']) for r in saved}
    else:
        assert len(saved) == records
    logs.sort()
    print('set',amax,fmin,'inner words',words,'prefixes',records,'hist',hist,'exceptions',exceptions,
          'logs x100', (logs[0],logs[len(logs)//2-1:len(logs)//2+1],logs[-1]) if logs else None,
          'heuristic and discrete x10^18 lower sums',probability,discrete,'pairs',pairs,flush=True)


def examples():
    for w in [(7,11,12,17,52,466,949),(4,5,6,15,24,37,71)]:
        N,h,g,e,z = pdata(w)
        assert local(N,h,g,e,z)
        T,M = 2*z*N,g*w[-1]+e
        admissible = [R for R in range(1,T//M+1) if not T%R and not (T//R-e)%g]
        c,d,i,b,x = w[2:]
        Ps = c*d*i+d*i+c*i+c*d+d
        rhs = Fraction(z*z,b*gcd(z,b))+Fraction(2*w[0]*(w[1]+1)*z*Ps,gcd(z,b)*x*x)
        print(w,pdata(w),(-N*N)%(h*h),Fraction(T,M),rhs,admissible,flush=True)


if __name__ == '__main__':
    examples()
    audit_scan()
    enumerate_cases(8,1,'local_surv.json')
    enumerate_cases(22,2,'local_surv_f2.json')
    enumerate_cases(96,4,'egypt8_f4.json')
