"""How obstructing odd primes leave the S-basis denominator."""
from math import isqrt
from probe_sden import split_c, run_candidate, v_p, primes_of

def survey(qmax, steps=10):
    # For each drop of an odd obstructing prime, record:
    # - index of first time v_p(d)=0
    # - whether p divided some earlier digit
    # - the valuation change and the digit valuation
    free_drop = []  # valuation hit 0 without p dividing any previous digit
    paid_drop = 0
    persist = 0
    total = 0
    # also: once p|b_i, is b_{i+1} divisible by p?
    forced = [0, 0]  # (times p|b_i and p|b_{i+1}, times p|b_i and not p|b_{i+1})
    forced_ex = []
    # stronger: min v_p(b_j for j>=i) when v_p(b_i)>0
    for q in range(1, qmax + 1):
        c, u = split_c(q * (q + 4))
        odd_obs_possible = [p for p in primes_of(c) if p % 2 == 1]
        if not odd_obs_possible:
            continue
        for j in range(1, c):
            if (j * q) % c == 0:
                continue
            r = run_candidate(q, j, steps=steps)
            if not r:
                continue
            odd_obs = [p for p in r["obstruct"] if p % 2 == 1]
            if not odd_obs:
                continue
            total += 1
            hist = r["hist"]
            digits = [h[1] for h in hist]
            for p in odd_obs:
                # first index with v_p(d)=0
                drop_i = None
                for (i, b, d, vals, pp, ss) in hist:
                    if vals.get(p, 0) == 0:
                        drop_i = i
                        break
                if drop_i is None:
                    persist += 1
                    continue
                earlier = digits[:drop_i]  # digits b_0 .. b_{drop_i-1} which produced x_{drop_i}
                if any(v_p(bb, p) > 0 for bb in earlier):
                    paid_drop += 1
                else:
                    if len(free_drop) < 15:
                        free_drop.append((q, j, p, drop_i, earlier, hist[drop_i][3], r["escaped"]))
            # digit forcing: if p|b_i then p|b_{i+1}?
            for p in odd_obs:
                for i in range(len(digits) - 1):
                    if v_p(digits[i], p) > 0:
                        if v_p(digits[i + 1], p) > 0:
                            forced[0] += 1
                        else:
                            forced[1] += 1
                            if len(forced_ex) < 10:
                                forced_ex.append((q, j, p, i, digits[i], digits[i + 1], digits[:8], r["escaped"]))
    print("qmax", qmax, "candidates_with_odd_obstruction", total)
    print("odd prime persisted all recorded steps", persist)
    print("drop paid by earlier digit", paid_drop, "free drop", len(free_drop), "shown", free_drop[:8])
    print("digit force: next also div", forced[0], "next not div", forced[1])
    print("force fail ex", forced_ex[:6])

if __name__ == "__main__":
    survey(300, 8)
