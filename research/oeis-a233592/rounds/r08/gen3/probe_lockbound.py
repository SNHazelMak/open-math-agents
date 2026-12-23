"""While unpaid, compare v_p(d), v_p(p) to v_p(c)-v_p(j)."""
from probe_sden import split_c, v_p, primes_of, norm3, step

def survey(qmax, steps):
    over = []
    max_excess = 0
    n = 0
    # also: v_p(d_i) + v_p(p_i) == v_p(c)-v_p(j) + v_p(p_i)? 
    # test equality v(d)+v(s) - v(p) constant? s val is 0.
    # test: v_p(p_i * d_i) is constant while unpaid? 
    const_fail = []
    const_ok = 0
    for q in range(1, qmax + 1):
        c, u = split_c(q * (q + 4))
        S2 = q * (q + 4)
        for j in range(1, c):
            if (j * q) % c == 0:
                continue
            obs = [(p, v_p(c, p) - v_p(j, p)) for p in primes_of(c) if p % 2 and v_p(c, p) > v_p(j, p)]
            if not obs:
                continue
            state = norm3(0, j, c)
            digits = []
            base = {}
            for i in range(steps):
                pp, ss, dd = state
                for p, pred in obs:
                    if any(v_p(b, p) > 0 for b in digits):
                        continue
                    n += 1
                    vd, vp = v_p(dd, p), v_p(pp, p)
                    if vd > pred and i >= 1:
                        if len(over) < 5:
                            over.append((q, j, p, i, vd, vp, pred, digits[:4]))
                        if vd - pred > max_excess:
                            max_excess = vd - pred
                    key = (q, j, p)
                    sig = vp + vd if vp < 50 else None
                    if i == 1:
                        base[key] = sig
                    elif i > 1 and sig is not None and base.get(key) is not None and sig != base[key]:
                        if len(const_fail) < 5:
                            const_fail.append((q, j, p, i, sig, base[key], digits[:5]))
                    elif i > 1 and sig is not None and sig == base.get(key):
                        const_ok += 1
                b, nxt = step(*state, S2)
                digits.append(b)
                if b > q or abs(nxt[2]) > 10**18:
                    break
                state = nxt
    print("unpaid samples", n, "v(d)>v(c)-v(j) excess max", max_excess, "ex", over[:3])
    print("v(p)+v(d) constant ok", const_ok, "fail", const_fail[:3])

if __name__ == "__main__":
    survey(100, 8)
