"""mu = d/s dynamics. Tail requires mu=2 and lambda=q."""
from fractions import Fraction as F
from probe_sden import split_c, norm3, step

def survey(qmax, steps):
    hit_mu2 = []
    mu_below_2 = []
    n = 0
    # L: mu_i is a rational > 2 for all i, and mu_{i+1} < mu_i when lambda_i < q
    dec = 0
    inc = 0
    # stronger lemma: mu_i * j / c is the reciprocal of an integer, or mu is always an even integer
    not_even_int = []
    even_int = 0
    for q in range(1, qmax + 1):
        c, u = split_c(q * (q + 4))
        if c <= 1:
            continue
        S2 = q * (q + 4)
        for j in range(1, c):
            if (j * q) % c == 0:
                continue
            state = norm3(0, j, c)
            prev_mu = None
            digits = []
            n += 1
            for i in range(steps):
                p, s, d = state
                if s == 0:
                    break
                mu = F(d, s)
                lam = F(p, s)
                if mu == 2 and lam == q:
                    hit_mu2.append((q, j, i))
                if i >= 1 and mu <= 2:
                    if len(mu_below_2) < 6:
                        mu_below_2.append((q, j, i, str(mu), str(lam), digits[:5]))
                if i >= 1:
                    if mu.denominator == 1 and mu.numerator % 2 == 0:
                        even_int += 1
                    else:
                        if len(not_even_int) < 4:
                            not_even_int.append((q, j, i, str(mu)))
                if prev_mu is not None and i >= 2:
                    if mu < prev_mu:
                        dec += 1
                    else:
                        inc += 1
                prev_mu = mu
                b, nxt = step(*state, S2)
                digits.append(b)
                if b > q or abs(nxt[2]) > 10**18:
                    break
                state = nxt
    print("orbits", n, "hit tail state", hit_mu2)
    print("mu<=2 examples", mu_below_2[:4])
    print("decrease", dec, "nondecrease", inc)
    print("even int count", even_int, "not even int ex", not_even_int[:3])

if __name__ == "__main__":
    survey(70, 6)
