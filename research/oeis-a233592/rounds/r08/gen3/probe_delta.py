"""Tests for three candidate lemmas on non-integral (q,j) orbits."""
from math import gcd
from probe_sden import split_c, v_p, primes_of, norm3, step

def survey(qmax, steps):
    # L2: N_i = (q+2)*s - p > 0 for all i>=1, and gcd(N_i, s_i) is divisible by an odd prime dividing c/gcd(c,j)
    # more precise L2: for i>=1, (q+2)*s - p > 0 and an odd obstructing prime divides (q+2)*s - p  OR divides the denominator of lambda-q? 
    # Test the clean statement:
    # L2a: (q+2)*s_i - p_i > 0 for all recorded i>=1
    # L2b: gcd( (q+2)*s - p , c ) > 1 for all i>=1
    l2a_fail = []
    l2b_fail = []
    l2a_ok = l2b_ok = 0
    # L3: in sqrt(k) coordinates, write x=(R+I*sqrt(k))/D.
    # For a candidate, R*c - I*j*0. 
    # L3: the integer p*j - s*0. Skip.
    # L3 (continued fraction contraction): y_i for i>=2 lies in (q/(q+1), 1) only at the tail.
    # Test L3: the conjugate gap 1/y - 1 - 1/x is never 1 for i>2. That's rho!=1, the conjecture.
    # L3 new: content of the form (A,B,C) satisfies e_{i+1} | (b_i - a) or something.
    # L4 backward: for t<q, U<t, the element x obtained by two backward steps from alpha
    # has trace zero only if U h = something impossible.
    # Test L4 computationally on a closed form.
    # L5: s_i divides j * P_{i} and d_i divides c * P_i, and the quotient d_i/s_i is constant? 
    quot_fail = []
    # L6: v_p(p_i) >= 1 whenever unpaid, for odd obstructing p, all i (including 0)
    unpaid_p_fail = []
    unpaid_ok = 0
    for q in range(1, qmax + 1):
        c, u = split_c(q * (q + 4))
        if c <= 1:
            continue
        S2 = q * (q + 4)
        for j in range(1, c):
            if (j * q) % c == 0:
                continue
            obs = [p for p in primes_of(c) if p % 2 and v_p(c, p) > v_p(j, p)]
            state = norm3(0, j, c)
            digits = []
            for i in range(steps):
                p, s, d = state
                if i >= 1 and s != 0:
                    N = (q + 2) * s - p
                    if N <= 0:
                        if len(l2a_fail) < 5:
                            l2a_fail.append((q, j, i, p, s, N, digits[:5]))
                    else:
                        l2a_ok += 1
                    if gcd(abs(N), c) <= 1:
                        if len(l2b_fail) < 5:
                            l2b_fail.append((q, j, i, N, c, digits[:5]))
                    else:
                        l2b_ok += 1
                if obs:
                    for pr in obs:
                        paid = any(v_p(b, pr) > 0 for b in digits)
                        if not paid and v_p(p, pr) < 1:
                            if len(unpaid_p_fail) < 5:
                                unpaid_p_fail.append((q, j, pr, i, p, s, d))
                        elif not paid:
                            unpaid_ok += 1
                b, nxt = step(*state, S2)
                digits.append(b)
                if b > q or abs(nxt[2]) > 10**18:
                    break
                state = nxt
    print("L2a positive numerator ok", l2a_ok, "fail", l2a_fail[:3])
    print("L2b gcd(N,c)>1 ok", l2b_ok, "fail", l2b_fail[:3])
    print("unpaid v(p)>=1 ok", unpaid_ok, "fail", unpaid_p_fail[:3])

if __name__ == "__main__":
    survey(60, 6)
