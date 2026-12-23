"""Is N=(q+2)s-p always a positive integer multiple of w=j(q+2)-c*a?"""
from math import isqrt, gcd
from probe_sden import split_c, norm3, step

def survey(qmax, steps):
    not_mult = []
    w_div_2s = []
    ok = 0
    n_orb = 0
    for q in range(1, qmax + 1):
        c, u = split_c(q * (q + 4))
        if c <= 1:
            continue
        S2 = q * (q + 4)
        for j in range(1, c):
            if (j * q) % c == 0:
                continue
            k = j * j * u
            a = isqrt(k)
            if a * a == k:
                continue
            w = j * (q + 2) - c * a
            if w <= 0:
                # shouldn't happen: a = floor(j sqrt u) < j sqrt u = j S/c, so c a < j S < j(q+2)
                not_mult.append(("w<=0", q, j, w, a))
                continue
            state = norm3(0, j, c)
            n_orb += 1
            digits = []
            for i in range(steps):
                p, s, d = state
                if i >= 1:
                    N = (q + 2) * s - p
                    if N % w != 0 or N // w <= 0:
                        if len(not_mult) < 6:
                            not_mult.append((q, j, i, N, w, s, p, digits[:4]))
                    else:
                        ok += 1
                    if s and (2 * s) % w == 0:
                        if len(w_div_2s) < 6:
                            w_div_2s.append((q, j, i, w, s, digits[:4]))
                b, nxt = step(*state, S2)
                digits.append(b)
                if b > q or abs(nxt[2]) > 10**18:
                    break
                state = nxt
    print("orbits", n_orb, "N multiple of w ok", ok, "fails", not_mult[:4])
    print("w divides 2s", w_div_2s[:4])

if __name__ == "__main__":
    survey(80, 6)
