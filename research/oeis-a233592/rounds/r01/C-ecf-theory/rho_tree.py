"""Exact backward Blazys tree from alpha_q. Record whether rho=2 occurs at depth>=2.

State represented by primitive (A,B,C) with A x^2 - B x - C = 0.
rho = B/C.
Inverse: preimage digit U legal iff 1 <= U and U*(S-like) condition via forms.
We use rational arithmetic on (tau, nu) = (B/A, C/A), rho=B/C.
"""
from fractions import Fraction as F
from math import gcd, isqrt
import sys

def content3(a,b,c):
    g = gcd(gcd(abs(a), abs(b)), abs(c))
    return g

def forward_ok_and_rho(A, B, C):
    return F(B, C)

def max_pre_U(A, B, C):
    """Largest U>=1 with U < -x'/(1+x'), or 0.
    x = (B + sqrt(D))/(2A), x' = (B - sqrt(D))/(2A)
    -x'/(1+x') = (sqrt(D)-B) / (2A + B - sqrt(D))
    U < (sqrt(D)-B)/(2A+B-sqrt(D))
    iff U(2A+B-sqrt(D)) < sqrt(D)-B
    iff U(2A+B) + B < sqrt(D) (U+1)
    iff [U(2A+B)+B]^2 < D (U+1)^2
    and U(2A+B)+B > 0 automatic.
    Also U < x which is weaker for our states? We still impose it.
    """
    D = B*B + 4*A*C
    # binary search
    lo, hi = 1, 10**6
    # upper guess: U < A+B+C or something
    hi = A + B + C + 5
    best = 0
    while lo <= hi:
        U = (lo+hi)//2
        left = U*(2*A+B) + B
        if left <= 0:
            lo = U+1
            continue
        if left*left < D*(U+1)*(U+1):
            # also U < x: 2 A U < B + sqrt(D), if 2AU <= B automatic, else (2AU-B)^2 < D
            if 2*A*U <= B or (2*A*U - B)**2 < D:
                best = U
                lo = U+1
            else:
                hi = U-1
        else:
            hi = U-1
    return best

def preimage_form(A, B, C, U):
    """Primitive form of I_U(x). Using formulas:
    x = U(y+1)/y, y root of A y^2 - B y - C = 0.
    Derive polynomial.
    y = U/(x-U) wait x = U + U/y so y = U/(x-U)
    Better: y = U (x) / (x - U)? x = U(y+1)/y = U + U/y, so y = U/(x-U).
    No: x - U = U/y, y = U/(x-U). Yes.
    We want polynomial of x.
    From earlier matrix or substitution.
    y = U/(x-U), plug into A y^2 - B y - C = 0:
    A U^2 - B U (x-U) - C (x-U)^2 = 0
    A U^2 - B U x + B U^2 - C (x^2 - 2 U x + U^2) = 0
    -C x^2 + (2 C U - B U) x + (A U^2 + B U^2 - C U^2) = 0
    Multiply -1: C x^2 + (B U - 2 C U) x + (C U^2 - A U^2 - B U^2) = 0
    C x^2 - U(2C - B) x - U^2 (A + B - C) = 0
    So A_raw = C, B_raw = U(2C - B), C_raw = U^2 (A+B-C)
    Need A_raw>0, B_raw>0, C_raw>0 for reduced.
    """
    A2 = C
    B2 = U * (2*C - B)
    C2 = U*U * (A + B - C)
    if A2 <= 0 or B2 <= 0 or C2 <= 0:
        return None
    g = content3(A2, B2, C2)
    return (A2//g, B2//g, C2//g)

def search(qmax, maxdepth):
    hits = []
    depth_counts = [0]*(maxdepth+1)
    max_d_for_q = {}
    for q in range(1, qmax+1):
        # root form (1,q,q), depth 0
        # BFS: (depth, A, B, C, digit_used)
        stack = [(0, 1, q, q)]
        seen = {(1, q, q)}
        local_max = 0
        while stack:
            depth, A, B, C = stack.pop()
            if depth > local_max:
                local_max = depth
            if depth >= 1:
                rho = F(B, C)
                if rho == 2:
                    hits.append((q, depth, A, B, C))
            if depth >= maxdepth:
                continue
            mu = max_pre_U(A, B, C)
            for U in range(1, mu+1):
                # digits non-decreasing forward means preimage digit U <= floor(y)
                # floor(y) = ? For reduced y, floor is the digit that was used to reach the child? 
                # We must enforce U <= floor(current)? No: the preimage has digit U, and the NEXT digit is floor(current state).
                # Nondecreasing: U <= floor(y).
                D = B*B + 4*A*C
                # floor(y) = floor( (B+isqrt(D))/(2A) )
                w = (B + isqrt(D)) // (2*A)
                if U > w:
                    continue
                pf = preimage_form(A, B, C, U)
                if pf is None:
                    continue
                if pf in seen and depth+1 > 2:
                    continue
                # verify triangle
                Ap,Bp,Cp = pf
                if not (Ap < Bp+Cp and Cp < Ap+Bp):
                    continue
                seen.add(pf)
                stack.append((depth+1, Ap, Bp, Cp))
                depth_counts[depth+1] += 1
        max_d_for_q[q] = local_max
    return hits, depth_counts, max_d_for_q

if __name__ == "__main__":
    qmax = int(sys.argv[1]) if len(sys.argv)>1 else 40
    md = int(sys.argv[2]) if len(sys.argv)>2 else 4
    hits, dc, mq = search(qmax, md)
    print("hits", hits[:30], "count", len(hits))
    print("depth counts", dc)
    from collections import Counter
    print("max depth hist", Counter(mq.values()))
