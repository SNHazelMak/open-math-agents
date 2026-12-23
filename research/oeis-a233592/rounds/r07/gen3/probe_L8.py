"""Does a middle digit divide z on random distinguished-style continuant ratios?"""
from fractions import Fraction as F
import random

def ratio(digits):
    # normalized r: r1=1, r2=1+1/b1 for odd? For even length stripped of a,
    # NB10: r1=1, r2=1, r_{i+1}=r_i + r_{i-1}/b_i for the even case? 
    # Use the even-length normalized bottom: r_1=1, r_2=1, then r_{i+1}=r_i+r_{i-1}/b_i
    # digits here are b2,...,b_{L-2} plus the steps. Simpler: full product.
    # r = H/z = P/p for the inner matrix. Compute P/p.
    X, Y, P, Q = 1, 0, 1, 1
    p = 1
    for d in digits:
        X, Y = X*d + Y, X*d
        P, Q = P*d + Q, P*d
        p *= d
    return F(P, p), p, P

def main():
    random.seed(2)
    counterex = 0
    holds = 0
    samples = []
    for _ in range(400):
        Ldigits = 5  # inner length for a medium even case
        digs = [random.randint(2, 12)]
        for i in range(Ldigits - 1):
            digs.append(digs[-1] + random.randint(0, 4))
        R, p, P = ratio(digs)
        # choose H multiple of denominator of R so z=H/R is integer? z = H * p / P
        # P/p = R, z = H / R = H * p / P. Need P | H p.
        # take H = P / gcd(P, p)
        g = gcd_int(P, p)
        H = P // g
        z = H * p // P
        if not (0 < z < H):
            continue
        mid = digs[len(digs)//2]
        if z % mid == 0:
            holds += 1
        else:
            counterex += 1
            if len(samples) < 4:
                samples.append((digs, H, z, mid))
    print("holds", holds, "counterex", counterex, "samples", samples)

def gcd_int(a, b):
    while b:
        a, b = b, a % b
    return a

if __name__ == "__main__":
    main()
