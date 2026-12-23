# The f=2 family b1=b2=3t, b3=3t+1, j=2t+2, u=2. Exact den sign and A comparison.
from math import isqrt

def check(tmax):
    pos = 0
    for t in range(1, tmax + 1):
        b1 = b2 = 3 * t
        b3 = 3 * t + 1
        j = 2 * t + 2
        z = 2 * t
        u = 2
        if j * j * u >= b1 * b1:
            continue
        p = b1 * b2 * b3
        Nu = b2 * (b1 + 1) + b3 * (b1 + b2)
        al4 = p + Nu
        ga4 = b1 * (b2 * b3 + b2 + b3)
        m = isqrt(j * j * u)
        den = p * p * m * m - u * ga4 * ga4 * z * z
        if den > 0:
            pos += 1
            num = 2 * u * ga4 * p * z * z
            print("den>0", t, "m", m, "den", den, "div", num % den == 0)
    print("tmax", tmax, "den>0", pos)

check(200)
