"""Probe c=7 candidates: do they escape above q within 3 steps?"""
from math import isqrt, gcd
from fractions import Fraction as F

def floor_sqrt_k_form(j, u):
    # x = j*sqrt(u), return successive floors until > q or 6 steps
    pass

def blazys_digits(k, steps, q):
    # exact floor of phi + th*sqrt(k)
    phi, th = F(0), F(1)
    digits = []
    for i in range(steps):
        d = phi.denominator * th.denominator // gcd(phi.denominator, th.denominator)
        n1 = int(phi * d)
        n2 = int(th * d)
        # floor((n1 + n2 sqrt k)/d)
        # n1 + n2 sqrt k < w d + d, etc.
        # compare (n1 + n2 sqrt k) vs m * d by squaring
        # find w = floor
        # binary search
        lo, hi = 0, n2 * isqrt(k) + abs(n1) + d + 5
        # better: w = (n1 + floor(n2 sqrt k)) // d if n2>0
        s = isqrt(n2*n2*k)
        # n2 sqrt k in [s, s+1)
        # floor((n1+s)/d) or +1 if n1+s < w d <= n1 + n2 sqrt
        base = (n1 + s) // d
        # check candidates base, base+1
        w = base
        for cand in (base, base+1, base-1):
            if cand < 0:
                continue
            # cand <= x < cand+1 iff cand*d <= n1 + n2 sqrt k < (cand+1)*d
            # left: n2 sqrt k >= cand*d - n1
            # right: n2 sqrt k < (cand+1)*d - n1
            left = cand*d - n1
            right = (cand+1)*d - n1
            # left <= n2 sqrt k < right
            if left < 0:
                left_ok = True
            else:
                left_ok = left*left <= n2*n2*k
            if right <= 0:
                right_ok = False
            else:
                right_ok = n2*n2*k < right*right
            if left_ok and right_ok:
                w = cand
                break
        digits.append(w)
        if w > q:
            return digits
        E = th*th*k - (phi - w)**2
        phi, th = -w*(phi-w)/E, w*th/E
    return digits

# find several q = 49*t - 4 with u=t*(49*t-4) squarefree and no extra squares in q
def squarefree(n):
    if n <= 0:
        return False
    p = 2
    while p*p <= n:
        if n % (p*p) == 0:
            return False
        p += 1 if p==2 else 2
    return True

found = 0
t = 1
examples = []
while found < 8 and t < 5000:
    q = 49*t - 4
    u = t * q
    # full square part of q(q+4)=49*u should be exactly 49, so u squarefree and gcd(u,49)=1
    if squarefree(u) and u % 7 != 0:
        examples.append((q, u, t))
        found += 1
    t += 1
print("examples", examples)
for q,u,_ in examples:
    print("q", q)
    for j in range(1,7):
        k = j*j*u
        digs = blazys_digits(k, 5, q)
        print("  j", j, "k", k, "digits", digs, "escape", digs[-1] > q)
