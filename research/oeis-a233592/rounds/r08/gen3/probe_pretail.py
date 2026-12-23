"""Is the pre-tail valuation shape (n,n,0) reachable on candidate orbits?"""
from probe_sden import split_c, v_p, primes_of, norm3, step

def survey(qmax, steps):
    equal_pos = []
    shapes = {}
    # also test a congruence lemma:
    # unpaid lock: if no earlier digit divisible by p, then v(s)=0 and v(d)>=1 and v(p_coeff)>=1
    # AND p_coeff / d ≡ 0 mod p, and s/d is a unit, and 
    # (p_coeff / s) is divisible by p? v(p)-v(s)>=1
    lock_fail = []
    # new: the ratio (p_coeff * c - s * j * q) or a fixed linear form
    # Test: v_p(p_coeff * j - s * 0) 
    # Hypothesis H: while p divides no digit, v_p(d) - v_p(s) = v_p(c) - v_p(j)  (constant!)
    const_fail = []
    const_ok = 0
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
            for i in range(steps):
                pp, ss, dd = state
                for p in obs:
                    trip = (min(v_p(pp, p), 9), min(v_p(ss, p), 9), min(v_p(dd, p), 9))
                    shapes[trip] = shapes.get(trip, 0) + 1
                    if trip[0] == trip[1] and trip[1] >= 1 and trip[2] == 0:
                        if len(equal_pos) < 8:
                            equal_pos.append((q, j, p, i, trip, digits[:6], pp, ss, dd))
                    earlier_paid = any(v_p(b, p) > 0 for b in digits)
                    if not earlier_paid:
                        predicted = v_p(c, p) - v_p(j, p)
                        # at i=0, d=c/gcd(j,c), s=j/gcd, p_coeff=0
                        if v_p(ss, p) != 0 or v_p(dd, p) < 1:
                            if len(lock_fail) < 5:
                                lock_fail.append(("lock", q, j, p, i, trip))
                        if v_p(dd, p) - v_p(ss, p) != predicted and v_p(pp, p) < 50:
                            # only after first step? record all failures
                            if len(const_fail) < 8:
                                const_fail.append((q, j, p, i, trip, predicted, digits[:4]))
                        else:
                            const_ok += 1
                b, nxt = step(*state, S2)
                digits.append(b)
                if b > q or abs(nxt[2]) > 10**24:
                    break
                state = nxt
    print("shapes with v(s)>0:")
    for k, v in sorted(shapes.items()):
        if k[1] > 0:
            print(" ", k, v)
    print("equal positive den0", equal_pos)
    print("lock fails", lock_fail)
    print("const gap fails", len(const_fail), const_fail[:6], "ok", const_ok)

if __name__ == "__main__":
    survey(180, 8)
