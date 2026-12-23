"""Dynamics of lambda = p/s relative to q on non-integral candidates."""
from fractions import Fraction as F
from probe_sden import split_c, norm3, step

def survey(qmax, steps):
    closer = 0  # some later |lam-q| < |lam_1-q|
    eq = 0
    n = 0
    examples = []
    # also: sign of (lambda_{i+1}-q)/(lambda_i-q)
    sign_flip = 0
    monotone_away = 0
    for q in range(1, qmax + 1):
        c, u = split_c(q * (q + 4))
        if c <= 1:
            continue
        S2 = q * (q + 4)
        for j in range(1, min(c, 40)):
            if (j * q) % c == 0:
                continue
            state = norm3(0, j, c)
            lams = []
            for i in range(steps):
                p, s, d = state
                if s == 0:
                    break
                lams.append(F(p, s))
                b, nxt = step(*state, S2)
                if b > q or abs(nxt[2]) > 10**16:
                    break
                state = nxt
            if len(lams) < 2:
                continue
            n += 1
            d1 = abs(lams[1] - q)
            if any(abs(lams[i] - q) < d1 for i in range(2, len(lams))):
                closer += 1
                if len(examples) < 6:
                    examples.append((q, j, [str(x) for x in lams[:5]]))
            if any(lams[i] == q for i in range(1, len(lams))):
                eq += 1
            # check if (lam-q) keeps sign and abs grows
            diffs = [lams[i] - q for i in range(1, len(lams))]
            if all(diffs[0] * d > 0 and abs(d) >= abs(diffs[0]) for d in diffs):
                monotone_away += 1
            if any(diffs[0] * d < 0 for d in diffs):
                sign_flip += 1
    print("n", n, "later closer to q than lambda_1", closer, "equals q", eq)
    print("monotone away", monotone_away, "sign flip", sign_flip)
    print("closer ex", examples)

if __name__ == "__main__":
    survey(80, 6)
