"""lambda = p/s in the S-basis. Tail and pre-tail both have lambda=q.
Does a non-integral candidate ever hit lambda=q?
"""
from fractions import Fraction as F
from probe_sden import split_c, norm3, step

def survey(qmax, steps):
    hit = []
    below = []
    above_always = 0
    crossed = 0
    n = 0
    min_ratio = None
    for q in range(1, qmax + 1):
        c, u = split_c(q * (q + 4))
        if c <= 1:
            continue
        S2 = q * (q + 4)
        for j in range(1, c):
            if (j * q) % c == 0:
                continue
            n += 1
            state = norm3(0, j, c)
            saw_below = False
            saw_eq = False
            ratios = []
            for i in range(steps):
                p, s, d = state
                if s == 0:
                    break
                lam = F(p, s)
                ratios.append(lam)
                if lam == q:
                    saw_eq = True
                    if len(hit) < 8:
                        hit.append((q, j, i, lam, state))
                if i >= 1 and lam < q:
                    saw_below = True
                    if len(below) < 6:
                        below.append((q, j, i, str(lam), int(q)))
                b, nxt = step(*state, S2)
                if b > q or abs(nxt[2]) > 10**18:
                    break
                state = nxt
            if saw_eq:
                pass
            elif saw_below:
                crossed += 1
            else:
                above_always += 1
            if ratios:
                r0 = ratios[0]  # index 0 is start lambda=0
                # first positive
                r1 = ratios[1] if len(ratios) > 1 else None
                if r1 is not None:
                    gap = r1 - q
                    if min_ratio is None or gap < min_ratio[0]:
                        min_ratio = (gap, q, j, r1)
    print("candidates", n, "lambda=q hits", len(hit), hit[:4])
    print("went below q", crossed, "stayed >= q after start", above_always)
    print("below examples", below[:4])
    print("closest lambda_1 - q", min_ratio)

if __name__ == "__main__":
    survey(120, 8)
