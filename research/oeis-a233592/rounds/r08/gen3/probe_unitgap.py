"""Fully cleared states: is the gap to alpha a p-adic unit, and does the step preserve that?"""
from probe_sden import split_c, v_p, primes_of, norm3, step

def survey(qmax, steps):
    bad_gap = []
    preserved_fail = []
    cleared_steps = 0
    preserved_ok = 0
    for q in range(1, qmax + 1):
        c, u = split_c(q * (q + 4))
        S2 = q * (q + 4)
        for j in range(1, c):
            if (j * q) % c == 0:
                continue
            obs = [p for p in primes_of(c) if p % 2 and v_p(c, p) > v_p(j, p)]
            if not obs:
                continue
            state = norm3(0, j, c)
            for i in range(steps - 1):
                p, s, d = state
                b, nxt = step(*state, S2)
                for pr in obs:
                    if v_p(p, pr) == 0 and v_p(s, pr) == 0 and v_p(d, pr) == 0:
                        cleared_steps += 1
                        g1 = v_p(2 * s - d, pr)
                        g2 = v_p(2 * p - q * d, pr)
                        if min(g1, g2) > 0:
                            if len(bad_gap) < 6:
                                bad_gap.append((q, j, pr, i, g1, g2))
                        # next state gap
                        p2, s2, d2 = nxt
                        if v_p(p2, pr) == 0 and v_p(s2, pr) == 0 and v_p(d2, pr) == 0:
                            h1 = v_p(2 * s2 - d2, pr)
                            h2 = v_p(2 * p2 - q * d2, pr)
                            if min(g1, g2) == 0 and min(h1, h2) > 0:
                                if len(preserved_fail) < 5:
                                    preserved_fail.append((q, j, pr, i, b, g1, g2, h1, h2))
                            elif min(g1, g2) == 0 and min(h1, h2) == 0:
                                preserved_ok += 1
                if b > q or abs(nxt[2]) > 10**18:
                    break
                state = nxt
    print("cleared samples", cleared_steps)
    print("cleared but gap positive", bad_gap)
    print("unit gap became positive", preserved_fail)
    print("unit gap stayed unit", preserved_ok)

if __name__ == "__main__":
    survey(100, 8)
