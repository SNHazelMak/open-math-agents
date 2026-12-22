"""Probe extend_both: free tails, blockers, and slot limits.

For consecutive primes p < q, and even x in the H1 range
[q*(p+1), q*q] with x % 6 == 0 and gcd(x, primorial(5..p)) == 1,
measure how far the symmetric step-6 sieve extends past its window
once two residue classes mod q are added.
"""
from sympy import primerange, nextprime, gcd, isprime

def primes_upto(n):
    return list(primerange(2, n + 1))

def sieving_primes(p):
    return [r for r in primerange(5, p + 1)]

def coprime_to_sieve(x, sprimes):
    for r in sprimes:
        if x % r == 0:
            return False
    return True

def old_hit(n, sprimes):
    """True if some sieving prime divides n (n may be negative; use abs)."""
    n = abs(n)
    if n <= 1:
        return False
    for r in sprimes:
        if n % r == 0:
            return True
    return False

def right_survivors(x, sprimes, max_s):
    """Offsets s >= 0 from the right junction where partner form is 6s-1.
    s=0 is the junction (partner abs 1). A position is a survivor if neither
    partner is hit by a sieving prime.
    """
    out = []
    for s in range(max_s + 1):
        w = 6 * s - 1 if s > 0 else 1
        # large partner is x - (x - w) = w on the small side for the right tail;
        # the other partner is x + (6*s - 1) - (6*s - 1) wait.
        # Right index i = a+1+s, F = x-1+6s, partner = 1-6s = -(6s-1).
        # Survivor iff no r|F and no r|partner.
        # partner abs = 6s-1 (or 1). F = x + 6s - 1.
        partner = 1 if s == 0 else 6 * s - 1
        large = x + partner - 2 if s == 0 else x + 6 * s - 1
        # For s=0, F = x-1, partner abs = 1. large should be x-1.
        if s == 0:
            large = x - 1
            partner = 1
        if not old_hit(partner, sprimes) and not old_hit(large, sprimes):
            out.append(s)
    return out

def left_survivors(x, sprimes, max_t, b=0):
    """Offsets t >= 0 from the left junction.
    b=0: |F| = 6t+1, other partner = x+6t+1? 
    i = -t, F = 6*(-t)-1 = -6t-1, abs = 6t+1.
    partner = x - F = x+6t+1.
    t=0: abs F = 1, partner = x+1. Yes both not hit (x+1 prime in H1, or at least
    we treat t=0 as survivor if x+1 not hit — for the probe we compute honestly).
    """
    out = []
    for t in range(max_t + 1):
        small = 6 * t + 1
        large = x + 6 * t + 1
        if t == 0:
            small = 1
            large = x + 1
        if not old_hit(small, sprimes) and not old_hit(large, sprimes):
            out.append(t)
    return out

def max_delta(x, q, right, left):
    """Longest interval containing the window, covered by 2 classes mod q.
    Right survivors at index a+1+s, left at index -t.
    a+1 = x//6 for H1 (x=6a+6 => a+1=x/6).
    Residues: right s -> (a+1+s) % q, left t -> (-t) % q.
    Search T,S up to the survivor lists.
    """
    a1 = (x // 6) % q
    # include the junctions always as survivors if present
    # binary-search style: increase until survivors don't fit in 2 classes
    # Since lists are short, enumerate feasible (T,S) by walking survivors.
    rs = right
    ls = left
    best = 0
    # An interval is determined by how many leading survivors we include
    # on each side. We may stop just before a survivor, so the reachable
    # offsets are (survivor_offset - 1) if we exclude it, or the survivor
    # offset if we include it.
    # Generate candidate cut points: just before each survivor, and at the
    # last checked offset if no further survivor.
    def cuts(surv, max_off):
        cs = []
        prev = -1
        for s in surv:
            cs.append(s - 1)  # exclude this survivor
            cs.append(s)      # include it
            prev = s
        if not surv or surv[-1] < max_off:
            cs.append(max_off)
        return sorted(set(c for c in cs if c >= 0))

    max_r = rs[-1] if rs else 0
    max_l = ls[-1] if ls else 0
    # also allow stopping at free positions before first extra survivor
    Rcands = cuts(rs, max_r)
    Lcands = cuts(ls, max_l)
    for S in Rcands:
        for T in Lcands:
            residues = set()
            ok = True
            for s in rs:
                if s <= S:
                    residues.add((a1 + s) % q)
                    if len(residues) > 2:
                        ok = False
                        break
            if not ok:
                continue
            for t in ls:
                if t <= T:
                    residues.add((-t) % q)
                    if len(residues) > 2:
                        ok = False
                        break
            if ok:
                # Delta = S + T + 2, but only if S,T are fully covered,
                # which they are if every survivor <= them is in the classes.
                # Positions between survivors are old-covered. Yes.
                best = max(best, S + T + 2)
    return best

def uniform_tail(q, b=0):
    s_r = (q - 1) // 6  # largest s with 6s-1 < q
    if b == 0:
        s_l = (q - 2) // 6  # largest t with 6t+1 < q
    else:
        s_l = (q - 1) // 6
    return 2 + s_l + s_r, s_l, s_r

def analyze_pair(p, max_x_scan=None, samples=None):
    q = nextprime(p)
    g = q - p
    sprimes = sieving_primes(p)
    delta_u, s_l, s_r = uniform_tail(q, 0)
    # H1 range
    lo = q * (p + 1)
    hi = q * q
    # align to 6
    if lo % 6:
        lo += 6 - (lo % 6)
    xs = []
    x = lo
    while x <= hi:
        if coprime_to_sieve(x, sprimes):
            xs.append(x)
        x += 6
    # also a wider sample of x coprime to the sieve, not only H1 range,
    # to see worst-case extension. Use x = q*(p+1) + 6*k for k up to a bound,
    # and random-ish x = 6*primorial-ish by stepping.
    max_s = q + 40  # look a bit past one full period of q
    rows = []
    for x in xs:
        # ensure x+1, x-1 not necessarily prime; still measure sieve extension
        rs = right_survivors(x, sprimes, max_s)
        ls = left_survivors(x, sprimes, max_s)
        # junctions should be survivors if x-1 and x+1 are not hit
        d = max_delta(x, q, rs, ls)
        # first right survivor offset (0 is junction)
        first_r = next((s for s in rs if s > 0), None)
        first_l = next((t for t in ls if t > 0), None)
        rows.append((x, d, first_r, first_l, q % x == 0 or x % q == 0))
    return {
        "p": p, "q": q, "g": g, "delta_u": delta_u, "s_l": s_l, "s_r": s_r,
        "n_x": len(xs), "rows": rows,
        "need": (g * (p + g - 1) - p - 1) / 6,
    }

def explain(p):
    """Dump the x achieving max delta, with survivor offsets."""
    info = analyze_pair(p)
    rows = info["rows"]
    if not rows:
        print("no x")
        return
    best = max(rows, key=lambda r: r[1])
    x = best[0]
    q = info["q"]
    sprimes = sieving_primes(p)
    rs = right_survivors(x, sprimes, q + 40)
    ls = left_survivors(x, sprimes, q + 40)
    print("best x", x, "delta", best[1], "q|x", x % q == 0, "a1", (x // 6) % q)
    print("right surv", rs[:12])
    print("left surv", ls[:12])
    print("x-1 hit", old_hit(x - 1, sprimes), "x+1 hit", old_hit(x + 1, sprimes))
    print("uniform", info["delta_u"], "need", round(info["need"], 2))

def scan_large(limit=400):
    """For every p in [5, limit), over H1-range x with both endpoints unsieved,
    record max Delta, uniform Delta, need, and partner-distance of the first
    extra survivor on each side.
    """
    print("p q g dU need nJ maxD extra max_s1 max_t1 above")
    p = 5
    worst_ratio = 0
    worst_p = None
    while p < limit:
        q = nextprime(p)
        g = q - p
        sprimes = sieving_primes(p)
        dU, s_l, s_r = uniform_tail(q, 0)
        need = (g * (p + g - 1) - p - 1) / 6.0
        lo = q * (p + 1)
        hi = q * q
        if lo % 6:
            lo += 6 - (lo % 6)
        maxD = None
        max_s1 = 0
        max_t1 = 0
        nJ = 0
        above = 0
        x = lo
        # scan only until two survivors; cap at 4*q to be safe
        cap = 4 * q
        while x <= hi:
            if coprime_to_sieve(x, sprimes) and not old_hit(x - 1, sprimes) and not old_hit(x + 1, sprimes):
                rs = right_survivors(x, sprimes, cap)
                ls = left_survivors(x, sprimes, cap)
                extra_r = [s for s in rs if s > 0]
                extra_l = [t for t in ls if t > 0]
                s1 = extra_r[0] if extra_r else cap + 1
                t1 = extra_l[0] if extra_l else cap + 1
                d = max_delta(x, q, rs, ls)
                nJ += 1
                if maxD is None or d > maxD:
                    maxD = d
                if s1 > max_s1:
                    max_s1 = s1
                if t1 > max_t1:
                    max_t1 = t1
                if d > need:
                    above += 1
            x += 6
        if nJ == 0:
            print(f"{p:4} {q:4} {g:2} {dU:4} {need:8.1f} 0")
        else:
            extra = maxD - dU
            # ratio of maxD to need; >1 would kill the configuration
            ratio = maxD / need if need > 0 else 0
            if g >= 4 and ratio > worst_ratio:
                worst_ratio = ratio
                worst_p = p
            print(f"{p:4} {q:4} {g:2} {dU:4} {need:8.1f} {nJ:3} {maxD:5} {extra:5} {max_s1:5} {max_t1:5} {above}")
        p = q
    print("worst ratio", worst_ratio, "at p", worst_p)

def main():
    ps = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
    print("p q g dU need nJ maxD minD maxExtra maxFirstR nAboveNeed")
    for p in ps:
        info = analyze_pair(p)
        sprimes = sieving_primes(p)
        kept = []
        for x, d, fr, fl, qdiv in info["rows"]:
            if old_hit(x - 1, sprimes) or old_hit(x + 1, sprimes):
                continue
            kept.append((x, d, fr, fl, qdiv))
        if not kept:
            print(f"{p:3} {info['q']:3} {info['g']:2} {info['delta_u']:3} {info['need']:8.2f} 0")
            continue
        ds = [r[1] for r in kept]
        frs = [r[2] for r in kept if r[2] is not None]
        extra = max(d - info["delta_u"] for d in ds)
        n_need = sum(1 for d in ds if d > info["need"])
        print(f"{p:3} {info['q']:3} {info['g']:2} {info['delta_u']:3} {info['need']:8.2f} {len(kept):3} {max(ds):4} {min(ds):4} {extra:4} {max(frs) if frs else None} {n_need}")
    print("--- explain outliers ---")
    for p in (7, 13, 19, 43, 47, 61, 97):
        print("P", p)
        explain(p)

def global_merge(p):
    """One full period: old max gap vs max gap after the best 2 residues mod q."""
    q = nextprime(p)
    sprimes = sieving_primes(p)
    P = 1
    for r in sprimes:
        P *= r
    lo = q * (p + 1)
    hi = q * q
    if lo % 6:
        lo += 6 - (lo % 6)
    chosen = None
    x = lo
    while x <= hi:
        if coprime_to_sieve(x, sprimes):
            chosen = x
            break
        x += 6
    if chosen is None:
        print(p, "no x")
        return
    x = chosen
    xmod = [x % r for r in sprimes]
    def is_surv(i):
        f = 6 * i - 1
        for r, xr in zip(sprimes, xmod):
            fr = f % r
            if fr == 0 or fr == xr:
                return False
        return True
    # one period, plus the first survivor of the next period so the last gap closes
    surv = [i for i in range(P + 1) if is_surv(i)]
    # also the translate by P of the first survivor, if not already included
    if surv[0] + P not in surv and surv[0] != 0:
        surv.append(surv[0] + P)
    elif is_surv(0):
        surv.append(P)
    surv = sorted(set(surv))
    old_gaps = [surv[i+1] - surv[i] - 1 for i in range(len(surv)-1)]
    old_max = max(old_gaps)
    best = old_max
    best_pair = None
    n = len(surv)
    for c1 in range(q):
        for c2 in range(c1, q):
            banned = (c1, c2)
            prev = None
            local = 0
            for s in surv:
                if s % q == c1 or s % q == c2:
                    continue
                if prev is not None:
                    gap = s - prev - 1
                    if gap > local:
                        local = gap
                prev = s
            if local > best:
                best = local
                best_pair = banned
    dU, _, _ = uniform_tail(q, 0)
    ends = (not old_hit(x - 1, sprimes), not old_hit(x + 1, sprimes))
    print(f"p={p} q={q} x={x} P={P} old_max={old_max} new_max={best} gain={best-old_max} dU={dU} pair={best_pair} ends_survive={ends} nsurv={n}")

if __name__ == "__main__":
    for p in (5, 7, 11, 13, 17):
        global_merge(p)
