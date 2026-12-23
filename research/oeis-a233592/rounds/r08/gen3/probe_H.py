"""Integer Lyapunov candidates on (p,s,d)."""
from math import gcd
from probe_sden import split_c, norm3, step

def survey(qmax, steps):
    # H = |2p - q d| + |2s - d| monotone?
    dec = inc = 0
    # L: gcd(2s-d, 2p-qd) is divisible by an odd prime of c, for all i
    # until that prime divides a digit
    gcd_fail = []
    gcd_ok = 0
    # L3: the ratio (2p - q d)/(2s - d) equals lambda? no.
    # At tail both zero. The slope (2p-qd)/(2s-d) should approach (q+S) derivative.
    # L: (2p - q*d) * j - (2s - d) * 0 
    # New invariant candidate from Hilbert 90:
    # beta = p + s*0, sigma.
    # Test L_inv: j*(2*p - q*d) - a*c*(2*s - d) is 0? unlikely.
    # Test the integer I = p*c - s*0 - d*a*j? 
    # From start p=0,s=j,d=c: want an invariant linear form vanishing at start and at tail.
    # Tail (p,s,d)~(q,1,2). Start (0,j,c).
    # A linear form vanishing at both: hard with one form.
    # Bilinear: the wedge of the state with the tail vector.
    # W = p*1 - s*q   ? at tail p/s=q so p - q s = 0. At start 0 - j q = -j q ≠ 0.
    # W = p - q*s. Tail: 0. Start: -q j.
    # Does an odd obstructing prime divide W for all i?
    w_fail = []
    w_ok = 0
    for q in range(1, qmax + 1):
        c, u = split_c(q * (q + 4))
        if c <= 1:
            continue
        S2 = q * (q + 4)
        obs_primes = []
        # filled per j
        for j in range(1, c):
            if (j * q) % c == 0:
                continue
            from probe_sden import primes_of, v_p
            obs = [p for p in primes_of(c) if p % 2 and v_p(c, p) > v_p(j, p)]
            state = norm3(0, j, c)
            digits = []
            prevH = None
            for i in range(steps):
                p, s, d = state
                if i >= 1 and obs:
                    W = p - q * s
                    for pr in obs:
                        if any(v_p(b, pr) > 0 for b in digits):
                            continue
                        if v_p(W, pr) < 1:
                            if len(w_fail) < 4:
                                w_fail.append((q, j, pr, i, W, p, s, d, digits[:4]))
                        else:
                            w_ok += 1
                    g = gcd(abs(2 * s - d), abs(2 * p - q * d))
                    # not testing further
                b, nxt = step(*state, S2)
                digits.append(b)
                if b > q or abs(nxt[2]) > 10**18:
                    break
                state = nxt
    print("unpaid v_p(p - q s)>=1 ok", w_ok, "fail", w_fail[:3])

if __name__ == "__main__":
    survey(80, 6)
