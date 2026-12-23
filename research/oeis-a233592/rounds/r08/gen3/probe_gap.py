"""p-adic valuation of the gap 2s-d and 2p-dq for obstructing odd primes."""
from probe_sden import split_c, v_p, primes_of, norm3, step

def survey(qmax, steps):
    # Track min(v(2s-d), v(2p - q d)) along the orbit. Call it gap valuation.
    # Lemma candidate: this gap valuation is 0 for all i>=1 on non-integral candidates.
    # If so, x never equals alpha (which needs both infinite).
    # Also record whether it ever becomes positive.
    pos = []
    zero_always = 0
    n = 0
    max_pos = 0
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
            local_pos = False
            for i in range(steps):
                p, s, d = state
                for pr in obs:
                    g1 = v_p(2 * s - d, pr)
                    g2 = v_p(2 * p - q * d, pr)
                    if min(g1, g2) > 0:
                        local_pos = True
                        if len(pos) < 8:
                            pos.append((q, j, pr, i, g1, g2, p, s, d))
                        if min(g1, g2) > max_pos:
                            max_pos = min(g1, g2)
                b, nxt = step(*state, S2)
                if b > q or abs(nxt[2]) > 10**18:
                    break
                state = nxt
            n += 1
            if not local_pos:
                zero_always += 1
    print("candidates", n, "gap val always 0", zero_always, "some positive", n - zero_always, "max", max_pos)
    print("pos ex", pos[:6])

if __name__ == "__main__":
    survey(80, 6)
