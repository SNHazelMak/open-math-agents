"""Maximal embedding slack 2C/(A*m) for rho=2 forms at distance>=2."""
from math import gcd, isqrt

def forward(A,B,C):
    D = B*B + 4*A*C
    w = (B + isqrt(D)) // (2*A)
    if w < 1:
        return None
    A1 = C + B*w - A*w*w
    B1 = w*(2*A*w - B)
    C1 = A*w*w
    if min(A1,B1,C1) <= 0:
        return None
    g = gcd(gcd(A1,B1),C1)
    return w, (A1//g, B1//g, C1//g)

def preimages(A,B,C):
    D = B*B + 4*A*C
    w = (B + isqrt(D))//(2*A)
    out = []
    for U in range(1, w+1):
        left = U*(2*A + B) + B
        if left*left >= D*(U+1)*(U+1):
            continue
        if 2*A*U > B and (2*A*U - B)**2 >= D:
            continue
        A2, B2, C2 = C, U*(2*C - B), U*U*(A + B - C)
        if min(A2,B2,C2) <= 0:
            continue
        g = gcd(gcd(A2,B2),C2)
        pf = (A2//g, B2//g, C2//g)
        fw = forward(*pf)
        if fw and fw[0]==U and fw[1]==(A,B,C):
            out.append(pf)
    return out

def least_m(C):
    m = 1
    cc = C
    p = 2
    while p*p <= cc:
        v = 0
        while cc % p == 0:
            cc //= p
            v += 1
        if v:
            m *= p ** ((v+1)//2)
        p += 1 if p==2 else 2
    if cc > 1:
        m *= cc
    return m

def scan(qmax, maxdepth):
    best = []
    n = 0
    unblocked = []
    for q in range(1, qmax+1):
        stack = [(0,1,q,q)]
        seen = {(1,q,q)}
        while stack:
            depth,A,B,C = stack.pop()
            if depth >= 2 and B==2*C:
                n += 1
                m = least_m(C)
                slack = (2*C) / (A*m)  # <1 means blocked
                best.append((slack, q, depth, A, C, m))
                if slack >= 1:
                    unblocked.append((q,depth,A,C,m,slack))
            if depth >= maxdepth:
                continue
            for pf in preimages(A,B,C):
                if pf not in seen:
                    seen.add(pf)
                    stack.append((depth+1, *pf))
    best.sort(reverse=True)
    print("deep", n, "unblocked", unblocked)
    print("top slack")
    for row in best[:15]:
        print(row)

if __name__ == "__main__":
    import sys
    scan(int(sys.argv[1]), int(sys.argv[2]))
