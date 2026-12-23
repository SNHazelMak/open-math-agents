"""Is N(2x_i+1)=1 along Blazys orbits of sqrt(k)?"""
from fractions import Fraction as F
from math import isqrt
from probe2 import step_state, isgood

def survey(K, steps):
    fail = []
    ok = 0
    for k in range(2, K + 1):
        a = isqrt(k)
        if a * a == k:
            continue
        R, I, D = 0, 1, 1
        for i in range(steps):
            b, (R, I, D) = step_state(R, I, D, k)
            # 2x+1 = (2R + D + 2 I sqrt k)/D
            # norm = (2R+D)^2 - k (2I)^2 all over D^2
            num = (2 * R + D) ** 2 - k * (2 * I) ** 2
            den = D * D
            N = F(num, den)
            if N == 1:
                ok += 1
            else:
                if len(fail) < 8:
                    fail.append((k, i + 1, str(N), b, isgood(k)))
                break
            if b > 10**8:
                break
    print("ok steps", ok, "fails", fail[:6])

if __name__ == "__main__":
    survey(30, 6)
