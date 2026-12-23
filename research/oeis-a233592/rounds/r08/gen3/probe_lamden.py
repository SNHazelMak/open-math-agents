"""Denominator of lambda: can it return to 1 after leaving 1?"""
from fractions import Fraction as F
from probe_sden import split_c, norm3, step

def survey(qmax, steps):
    ret = []
    n = 0
    left = 0
    # also record gcd(den(lambda_i), c) 
    den_pattern = {}
    for q in range(1, qmax + 1):
        c, u = split_c(q * (q + 4))
        if c <= 1:
            continue
        S2 = q * (q + 4)
        for j in range(1, c):
            if (j * q) % c == 0:
                continue
            state = norm3(0, j, c)
            dens = []
            digits = []
            for i in range(steps):
                p, s, d = state
                if s == 0:
                    break
                lam = F(p, s)
                if i >= 1:
                    dens.append(lam.denominator)
                b, nxt = step(*state, S2)
                digits.append(b)
                if b > q or abs(nxt[2]) > 10**18:
                    break
                state = nxt
            if not dens:
                continue
            n += 1
            # return to 1 after a >1
            seen_big = False
            for t, den in enumerate(dens):
                if den > 1:
                    seen_big = True
                    left += 1
                    break
            if seen_big:
                # only count left once per orbit; check return
                idx = next(t for t, den in enumerate(dens) if den > 1)
                if any(den == 1 for den in dens[idx + 1 :]):
                    if len(ret) < 8:
                        ret.append((q, j, dens[:8], digits[:8]))
    print("orbits", n, "left den=1", left, "returned to den=1", len(ret))
    print("returns", ret[:5])

if __name__ == "__main__":
    survey(100, 7)
