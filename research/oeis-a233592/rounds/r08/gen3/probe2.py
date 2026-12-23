"""Exact Blazys orbit via x = (R + I*sqrt(k))/D, gcd(R,I,D)=1, D>0, I>0."""
from math import isqrt, gcd

def norm_triple(R, I, D):
    g = gcd(gcd(abs(R), abs(I)), abs(D))
    if D < 0:
        R, I, D = -R, -I, -D
    return R // g, I // g, D // g

def floor_x(R, I, D, k):
    # floor( (R + I*sqrt(k))/D ), D>0
    # find largest b with b*D - R <= I*sqrt(k), i.e. if b*D<=R then ok if I>0
    # (b D - R)^2 <= I^2 k if b D >= R, else b is too small? 
    # b <= (R + I sqrt k)/D
    # start from a reasonable estimate
    # compare (b*D - R) with I*sqrt(k)
    lo = 0
    # upper: (R + I*(isqrt(k)+1))/D + 2
    hi = (R + I * (isqrt(k) + 1)) // D + 2
    # binary search
    while lo < hi:
        mid = (lo + hi + 1) // 2
        # mid <= x iff mid*D - R <= I*sqrt(k)
        left = mid * D - R
        if left <= 0:
            lo = mid
            continue
        # left^2 <= I^2 * k
        if left * left <= (I * I) * k:
            lo = mid
        else:
            hi = mid - 1
    return lo

def step_state(R, I, D, k):
    b = floor_x(R, I, D, k)
    # x - b = (R - b D + I sqrt k)/D
    # x_next = b / (x-b) = b D / ( (R-bD) + I sqrt k )
    # = b D ( (bD - R) + I sqrt k ) / ( I^2 k - (R-bD)^2 )
    num_r = b * D * (b * D - R)  # rational part of numerator before den
    num_i = b * D * I
    den = I * I * k - (R - b * D) ** 2
    # x_next = (num_r + num_i sqrt k) / den ? 
    # b D * ((bD-R) + I sqrt k) / (I^2 k - (R-bD)^2)
    # and I^2 k - (R-bD)^2 = I^2 k - (bD - R)^2
    # note den = - N * D^2 or similar; sign: x>b so den and the conjugate should make this positive.
    # (R-bD)^2 - I^2 k is negative of the field norm times D^2, and since x>b>0 and conjugate x' < b? 
    # Use den = (bD - R)^2 - I^2 k   which is negative? 
    # x-b > 0 so R-bD + I sqrt k > 0. The norm (R-bD)^2 - I^2 k < 0 because |conjugate| might differ.
    # Standard rationalization:
    # 1/(p + q sqrt k) = (p - q sqrt k)/(p^2 - q^2 k)
    # p = R-bD, q = I, p^2 - q^2 k < 0 typically.
    # x_next = b * D * (p - q sqrt k) / (p^2 - q^2 k) ? NO
    # x-b = (p + q sqrt k)/D, so 1/(x-b) = D / (p + q sqrt k) = D (p - q sqrt k)/(p^2 - q^2 k)
    # x_next = b * D * (p - q sqrt k) / (p^2 - q^2 k)
    p = R - b * D
    q = I
    nrm = p * p - q * q * k
    # x_next = b*D*(p - q sqrt k)/nrm = (-b*D*q sqrt k + b*D*p)/nrm
    return b, norm_triple(b * D * p, -b * D * q, nrm)

def isgood(k):
    a = isqrt(k)
    g = k - a * a
    return g > 0 and (2 * a * a) % g == 0

def orbit(k, steps, bcap=10**9):
    R, I, D = 0, 1, 1
    out = []
    for i in range(steps):
        b, (R2, I2, D2) = step_state(R, I, D, k)
        out.append((b, R, I, D))
        if b > bcap or abs(D2) > 10**18 or abs(I2) > 10**18:
            break
        R, I, D = R2, I2, D2
    return out

def check_good():
    # known good: k=2 should give digits 1,2,4,4,4
    print("k=2", [t[0] for t in orbit(2, 6)])
    # k=3: a=1,g=2, 2a^2=2, g|2, b1=1, q=2
    print("k=3", [t[0] for t in orbit(3, 6)])
    # k=5 not good? a=2,g=1, 2a^2=8, 1|8, good, b1=8, q=16
    print("k=5", [t[0] for t in orbit(5, 5)])
    # k=6 a=2 g=2, 8%2=0 good, b1=4, q=8
    print("k=6", [t[0] for t in orbit(6, 5)])
    # k=7 a=2 g=3, 8%3 !=0 not good
    print("k=7", [t[0] for t in orbit(7, 8)])

if __name__ == "__main__":
    check_good()
