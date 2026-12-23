"""Find all rho=2 forms at distance>=2 with A*A <= 4*C, and record their digit words."""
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
        A2 = C
        B2 = U*(2*C - B)
        C2 = U*U*(A + B - C)
        if min(A2,B2,C2) <= 0:
            continue
        g = gcd(gcd(A2,B2),C2)
        pf = (A2//g, B2//g, C2//g)
        fw = forward(*pf)
        if fw is None or fw[0] != U or fw[1] != (A,B,C):
            continue
        out.append(pf)
    return out

def scan(qmax, maxdepth):
    exc = []
    total_deep = 0
    for q in range(1, qmax+1):
        stack = [(0, 1, q, q, ())]
        seen = {(1,q,q)}
        while stack:
            depth, A, B, C, word = stack.pop()
            if depth >= 2 and B == 2*C:
                total_deep += 1
                if A*A <= 4*C:
                    exc.append((q, depth, A, C, word))
            if depth >= maxdepth:
                continue
            for pf in preimages(A,B,C):
                if pf in seen:
                    continue
                seen.add(pf)
                # digit is recovered by forward
                U = forward(*pf)[0]
                stack.append((depth+1, pf[0], pf[1], pf[2], word+(U,)))
    print("deep", total_deep, "exc", len(exc))
    for e in exc:
        print(e)

if __name__ == "__main__":
    import sys
    scan(int(sys.argv[1]), int(sys.argv[2]))
