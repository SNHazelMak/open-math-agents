"""Length-5 distinguished defect-1: is the continuant A ever an integer >=1?"""
import math

def fibres(j, u):
    """Yield (b1,b2,b3) with Nu(j-1)=p, b1<=b2<=b3, b1 > j*sqrt(u)."""
    s = j - 1
    # b1 > j sqrt(u), b1 <= 3s
    lo = int(math.floor(j * math.sqrt(u))) + 1
    hi = 3 * s
    out = []
    for b1 in range(max(lo, 1), hi + 1):
        # b2 from b1 to s(2b1+1)/(b1-s) if b1>s
        if b1 <= s:
            continue
        b2_max = s * (2 * b1 + 1) // (b1 - s)
        for b2 in range(b1, b2_max + 1):
            delta = b1 * b2 - s * (b1 + b2)
            if delta <= 0:
                continue
            # b3 = s*b2*(b1+1)/delta
            num = s * b2 * (b1 + 1)
            if num % delta != 0:
                continue
            b3 = num // delta
            if b3 < b2:
                continue
            # check Nu(j-1)=p
            # Nu = b2(b1+1)+b3(b1+b2), p=b1*b2*b3
            Nu = b2 * (b1 + 1) + b3 * (b1 + b2)
            p = b1 * b2 * b3
            if Nu * s != p:
                continue
            out.append((b1, b2, b3, Nu, p))
    return out

def ratio_size(j, u, b1, b2, b3):
    s = j - 1
    z = s  # f=1, t0=1
    p = b1 * b2 * b3
    # ga_4 = b1(b2*b3+b2+b3)
    ga = b1 * (b2 * b3 + b2 + b3)
    Nu = b2 * (b1 + 1) + b3 * (b1 + b2)
    m = int(math.isqrt(j * j * u))
    den = Nu * Nu * m * m - u * ga * ga
    num = 2 * u * ga * Nu * s
    return num, den, m

# sample a few j
for j in (5, 8, 20, 50, 101):
    for u in (2, 3, 5):
        fib = fibres(j, u)
        big = 0
        pos = 0
        sample = None
        for b1, b2, b3, Nu, p in fib:
            num, den, m = ratio_size(j, u, b1, b2, b3)
            if den > 0:
                pos += 1
                if num >= den:
                    big += 1
                    if sample is None:
                        sample = (b1, b2, b3, num, den)
        if fib:
            print(f"j={j} u={u} fibres={len(fib)} den>0={pos} num>=den={big} sample={sample}")
