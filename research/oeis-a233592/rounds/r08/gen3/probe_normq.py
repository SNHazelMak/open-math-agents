"""Does field norm of x_i ever equal -q on a non-integral candidate?"""
from fractions import Fraction as F
from probe_sden import split_c, norm3, step

def survey(qmax, steps):
    hits = []
    # also test: nu_i = -N(x_i) is a reciprocal of an integer times q? 
    # Lemma: -N(x_i) = q * (square rational) only at tail.
    # Cheaper lemma L: the denominator of N(x_i)+q in lowest terms is > 1 for all i, 
    # while at the tail it is 0. That's automatic if N+q != 0.
    # Test a structural identity:
    # L: (lambda^2 - q(q+4))/mu^2 + q = (lambda - q)(lambda + q + 4?)/mu^2 or factor.
    # N+q = (lambda^2 - S^2)/mu^2 + q = (lambda^2 - q^2 - 4q + q mu^2)/mu^2
    # = (lambda^2 - (q+2)^2 + 4 + q mu^2)/mu^2
    # Lemma candidate that might be true and useful:
    # the rational (2 - mu) is never zero, and its valuation at obstructing primes is positive until payment.
    n = 0
    mu_cong = []
    # L_mu: for an odd obstructing p, while unpaid, v_p(mu) < 0 (since v(d)>=1, v(s)=0, mu=d/s)
    # already part of the lock.
    # New L: b_i = floor( (lambda + something) ). 
    # Integrality lemma for R2.H1 (odd q):
    # if q is odd and the candidate is non-integral, then b_1 >= q.
    # This would close odd q immediately if true! NB and data say escape depth can be 19, so b_1 < q sometimes.
    odd_b1_ge_q = 0
    odd_b1_lt_q = 0
    odd_ex = []
    for q in range(1, qmax + 1):
        c, u = split_c(q * (q + 4))
        if c <= 1:
            continue
        S2 = q * (q + 4)
        for j in range(1, c):
            if (j * q) % c == 0:
                continue
            state = norm3(0, j, c)
            p, s, d = state
            b, nxt = step(*state, S2)
            n += 1
            if q % 2 == 1:
                if b >= q:
                    odd_b1_ge_q += 1
                else:
                    odd_b1_lt_q += 1
                    if len(odd_ex) < 4:
                        odd_ex.append((q, j, b, c))
            # norm
            if s:
                N = F(p * p - s * s * S2, d * d)
                if N == -q:
                    hits.append((q, j, 0))
            # follow a few steps for N==-q
            state = nxt
            for i in range(1, steps):
                p, s, d = state
                if s and d:
                    N = F(p * p - s * s * S2, d * d)
                    if N == -q:
                        hits.append((q, j, i))
                b, nxt = step(*state, S2)
                if b > q or abs(nxt[2]) > 10**16:
                    break
                state = nxt
    print("orbits", n, "N=-q hits", hits[:5], "count", len(hits))
    print("odd q b1>=q", odd_b1_ge_q, "b1<q", odd_b1_lt_q, "ex", odd_ex)

if __name__ == "__main__":
    survey(40, 5)
