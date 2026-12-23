"""Collect primitive forms with rho=B/C=2 that forward-reach (1,q,q), with verified steps."""
from math import gcd, isqrt

def forward(A,B,C):
    D = B*B + 4*A*C
    s = isqrt(D)
    w = (B + s) // (2*A)
    if w < 1:
        return None
    A1 = C + B*w - A*w*w
    B1 = w*(2*A*w - B)
    C1 = A*w*w
    if min(A1,B1,C1) <= 0:
        return None
    g = gcd(gcd(A1,B1),C1)
    return w, (A1//g, B1//g, C1//g)

def reaches(A,B,C, limit=12):
    digits = []
    seen = set()
    for i in range(limit):
        if (A,B,C) in seen:
            return None
        seen.add((A,B,C))
        if A == 1 and B == C and B > 0:
            return digits, B
        nxt = forward(A,B,C)
        if nxt is None:
            return None
        w, (A,B,C) = nxt
        digits.append(w)
    return None

def preimages(A,B,C, Umax=None):
    D = B*B + 4*A*C
    s = isqrt(D)
    w = (B + s)//(2*A)
    # legal U: 1..w-? and conjugate inequality strict
    # left^2 < D (U+1)^2 and left>0, and U < w (nondecreasing, strict if we want proper? U<=w)
    out = []
    hi = w
    for U in range(1, hi+1):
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
        # verify forward
        fw = forward(*pf)
        if fw is None or fw[0] != U or fw[1] != (A,B,C):
            continue
        out.append((U, pf))
    return out

def collect(qmax, maxdepth):
    rows = []
    for q in range(1, qmax+1):
        # BFS from (1,q,q)
        stack = [(0, 1, q, q)]
        seen = {(1,q,q)}
        while stack:
            depth, A, B, C = stack.pop()
            if depth >= 1 and B == 2*C:
                rows.append((q, depth, A, B, C))
            if depth >= maxdepth:
                continue
            for U, pf in preimages(A,B,C):
                if pf in seen:
                    continue
                seen.add(pf)
                stack.append((depth+1, *pf))
    return rows

if __name__ == "__main__":
    import sys
    qmax = int(sys.argv[1]) if len(sys.argv)>1 else 40
    md = int(sys.argv[2]) if len(sys.argv)>2 else 6
    rows = collect(qmax, md)
    print("count", len(rows))
    for r in rows:
        q, depth, A, B, C = r
        # sqrt(k) embedding test: gcd(A,C) should be 1 for x_1, C|a^2, a<=2C/A
        # least m>0 with C|m^2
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
            p += 1 if p == 2 else 2
        if cc > 1:
            m *= cc
        amax = (2*C)//A if A else 0
        blocked = m > amax
        flag = "EXC" if (depth >= 2 and A*A <= 4*C) else ""
        if depth == 1 or flag or not blocked:
            print(r, "m", m, "amax", amax, "blocked", blocked, "A2", A*A, "4C", 4*C, flag)
