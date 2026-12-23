"""Valuation triples of obstructing odd primes in the S-basis."""
from probe_sden import split_c, v_p, primes_of, norm3, step

def triples(qmax, steps=8):
    seen = {}
    transitions = {}
    bad_tail_possible = []
    max_after_pay = 0
    after_pay_hist = {}
    for q in range(1, qmax + 1):
        qq = q * (q + 4)
        c, u = split_c(qq)
        odd = [p for p in primes_of(c) if p % 2 and any(v_p(c, p) > v_p(j, p) for j in range(1, c))]
        if not odd:
            continue
        S2 = qq
        for j in range(1, c):
            if (j * q) % c == 0:
                continue
            obs = [p for p in odd if v_p(c, p) > v_p(j, p)]
            if not obs:
                continue
            p0, s0, d0 = norm3(0, j, c)
            state = (p0, s0, d0)
            paid_at = {p: None for p in obs}
            for i in range(steps):
                b, nxt = step(*state, S2)
                pp, ss, dd = state
                for p in obs:
                    trip = (v_p(pp, p), v_p(ss, p), v_p(dd, p))
                    seen[trip] = seen.get(trip, 0) + 1
                    if v_p(b, p) > 0 and paid_at[p] is None:
                        paid_at[p] = i
                    # transition
                    pp2, ss2, dd2 = nxt
                    trip2 = (v_p(pp2, p), v_p(ss2, p), v_p(dd2, p))
                    key = (trip, v_p(b, p) > 0, trip2)
                    transitions[key] = transitions.get(key, 0) + 1
                    # tail impossible if v_p(dd)>0 or (v_p(2*ss - dd)>0) since 2s=d at tail
                    # record if trip has v(d)=0 and v(s)=0 and v(p_coeff) could match q/2
                if b > q or abs(nxt[2]) > 10**18:
                    esc = i
                    break
                state = nxt
            else:
                esc = None
            for p, t in paid_at.items():
                if t is None:
                    continue
                # steps after payment until escape
                if esc is None:
                    span = steps - t
                else:
                    span = esc - t
                after_pay_hist[span] = after_pay_hist.get(span, 0) + 1
                if span > max_after_pay:
                    max_after_pay = span
    print("triples", sorted(seen.items(), key=lambda kv: -kv[1])[:20])
    print("n triples", len(seen), "n trans", len(transitions))
    print("transitions:")
    for k, v in sorted(transitions.items(), key=lambda kv: -kv[1])[:25]:
        print(" ", k, v)
    print("after pay span hist", dict(sorted(after_pay_hist.items())))
    print("max after pay", max_after_pay)

if __name__ == "__main__":
    triples(250, 10)
