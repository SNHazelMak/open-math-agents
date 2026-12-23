"""After an odd obstructing prime is cleared from (p,s,d), can lambda ≡ q mod p?"""
from fractions import Fraction as F
from probe_sden import split_c, v_p, primes_of, norm3, step

def survey(qmax, steps):
    cong_hits = []
    cleared = 0
    never_cong = 0
    n_obs = 0
    # also track lambda denominator's odd obstructing part
    den_cleared_and_eq_mod = 0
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
            digits = []
            seen_clear_cong = {p: False for p in obs}
            seen_clear = {p: False for p in obs}
            for i in range(steps):
                pp, ss, dd = state
                if ss:
                    lam = F(pp, ss)
                    for p in obs:
                        if v_p(pp, p) == 0 and v_p(ss, p) == 0 and v_p(dd, p) == 0:
                            seen_clear[p] = True
                            # lambda mod p
                            if lam.denominator % p != 0:
                                if (lam.numerator * pow(int(lam.denominator % p), -1, p) - (q % p)) % p == 0:
                                    seen_clear_cong[p] = True
                                    if len(cong_hits) < 10:
                                        cong_hits.append((q, j, p, i, str(lam), digits[:6]))
                b, nxt = step(*state, S2)
                digits.append(b)
                if b > q or abs(nxt[2]) > 10**18:
                    break
                state = nxt
            for p in obs:
                n_obs += 1
                if seen_clear[p]:
                    cleared += 1
                    if not seen_clear_cong[p]:
                        never_cong += 1
    print("obs instances", n_obs, "cleared", cleared, "cleared but never cong q", never_cong)
    print("cong hits", len(cong_hits))
    for h in cong_hits[:8]:
        print(" ", h)

if __name__ == "__main__":
    survey(150, 8)
