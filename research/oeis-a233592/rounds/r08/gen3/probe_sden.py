"""S-basis denominator of candidate orbits x_0 = (j/c)*S.

x = (p + s*S)/d, S^2 = q(q+4), gcd(p,s,d)=1, d>0.
Tail alpha = (q+S)/2 has odd part of d equal to 1.
"""
from math import isqrt, gcd

def split_c(n):
    n = abs(n)
    c, u, p = 1, 1, 2
    m = n
    while p * p <= m:
        if m % p == 0:
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            c *= p ** (e // 2)
            if e % 2:
                u *= p
        p += 1 if p == 2 else 2
    if m > 1:
        u *= m
    return c, u

def v_p(n, p):
    n = abs(int(n))
    if n == 0:
        return 99
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v

def norm3(p, s, d):
    g = gcd(gcd(abs(p), abs(s)), abs(d))
    if d < 0:
        p, s, d = -p, -s, -d
    return p // g, s // g, d // g

def floor_x(p, s, d, S2):
    # floor( (p + s*sqrt(S2))/d )
    lo, hi = 0, (abs(p) + abs(s) * (isqrt(S2) + 1)) // d + 3
    while lo < hi:
        mid = (lo + hi + 1) // 2
        left = mid * d - p
        if left <= 0:
            lo = mid
            continue
        if left * left <= (s * s) * S2:
            lo = mid
        else:
            hi = mid - 1
    return lo

def step(p, s, d, S2):
    b = floor_x(p, s, d, S2)
    # x-b = (p - b d + s S)/d
    pp = p - b * d
    # x_next = b*d / (pp + s S) = b*d*(pp - s S)/(pp^2 - s^2 S2)
    nrm = pp * pp - s * s * S2
    return b, norm3(b * d * pp, -b * d * s, nrm)

def primes_of(n):
    n = abs(n)
    ps = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            ps.append(p)
            while n % p == 0:
                n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        ps.append(n)
    return ps

def run_candidate(q, j, steps=20, bcap=10**12):
    qq = q * (q + 4)
    c, u = split_c(qq)
    if j <= 0 or j >= c:
        return None
    S2 = qq
    k = j * j * u
    # good if s*q = j*q/c is integer? target is k*q = M^2 (q+4), i.e. j*q/c integer?
    # k q = j^2 u * q = j^2 * q(q+4)/c^2 * q / q wait
    # k q / (q+4) = j^2 u * q / (q+4) = j^2 * c^2 u / (q+4) * q / c^2 = j^2 q / (q+4) * (q+4)/1?
    # u = qq / c^2 = q(q+4)/c^2
    # k*(q+4)/q = j^2 u (q+4)/q = j^2 (q+4)^2 / c^2 * q/q? 
    # square_ratio: k q = M^2 (q+4) iff M^2 = k q/(q+4) = j^2 u q/(q+4) = j^2 q^2 / c^2
    # iff c divides j q. Since gcd(q, q+4)|4, for odd part gcd(c,q) is small.
    good = (j * q) % c == 0
    p, s, d = norm3(0, j, c)
    hist = []
    cleared = []
    obstruct = [pr for pr in primes_of(c) if v_p(c, pr) > v_p(j, pr)]
    for i in range(steps):
        b, (p2, s2, d2) = step(p, s, d, S2)
        vals = {pr: v_p(d, pr) for pr in obstruct}
        hist.append((i, b, d, vals, p, s))
        if b > q:
            return dict(q=q, j=j, c=c, u=u, good=good, escaped=i, hist=hist, obstruct=obstruct, hit=False)
        # hit tail? x = alpha means (p + s S)/d = (q + S)/2
        # so p/d = q/2 and s/d = 1/2, i.e. 2p = q d and 2s = d
        if d != 0 and 2 * s == d and 2 * p == q * d:
            return dict(q=q, j=j, c=c, u=u, good=good, escaped=None, hist=hist, obstruct=obstruct, hit=True, hit_at=i)
        if abs(d2) > 10**18 or b > bcap:
            return dict(q=q, j=j, c=c, u=u, good=good, escaped="overflow", hist=hist, obstruct=obstruct, hit=False)
        p, s, d = p2, s2, d2
    return dict(q=q, j=j, c=c, u=u, good=good, escaped=None, hist=hist, obstruct=obstruct, hit=False)

def survey(qmax=400, steps=12):
    # For each q with a square factor in (q+4)/gcd(q,4), test all j.
    persist = 0
    drop = 0
    hit_bad = 0
    escape = 0
    no_ob = 0
    examples_drop = []
    examples_persist_deep = []
    min_drop_step = {}
    for q in range(1, qmax + 1):
        c, u = split_c(q * (q + 4))
        if c == 1:
            continue
        # reduced squarefree terminal excludes (q+4)/gcd(q,4) squarefree, which is related but not identical to c=1
        for j in range(1, c):
            if (j * q) % c == 0:
                continue  # good integral ratio, skip
            r = run_candidate(q, j, steps=steps)
            if r is None:
                continue
            if not r["obstruct"]:
                no_ob += 1
                continue
            if r["hit"]:
                hit_bad += 1
                print("HIT", r["q"], r["j"], r["hit_at"])
                continue
            # did any obstructing valuation hit 0 before escape?
            dropped = False
            drop_at = None
            for (i, b, d, vals, p, s) in r["hist"]:
                if any(vals[pr] == 0 for pr in r["obstruct"]):
                    dropped = True
                    drop_at = i
                    break
            if r["escaped"] == "overflow":
                # inconclusive
                if dropped:
                    drop += 1
                continue
            if isinstance(r["escaped"], int):
                escape += 1
                if dropped:
                    drop += 1
                    if len(examples_drop) < 12:
                        examples_drop.append((q, j, r["c"], r["obstruct"], drop_at, r["escaped"], r["hist"][drop_at][3]))
                    min_drop_step[drop_at] = min_drop_step.get(drop_at, 0) + 1
                else:
                    persist += 1
            else:
                # survived all steps below q
                if dropped:
                    drop += 1
                    if len(examples_drop) < 12:
                        examples_drop.append((q, j, r["c"], "survived", drop_at, r["hist"][drop_at]))
                else:
                    persist += 1
                    if len(examples_persist_deep) < 8:
                        examples_persist_deep.append((q, j, r["c"], r["obstruct"], r["hist"][-1][0], r["hist"][-1][1], r["hist"][-1][3]))
    print("qmax", qmax, "steps", steps)
    print("escape", escape, "persist_until_escape_or_end", persist, "dropped", drop, "hit_bad", hit_bad, "no_ob", no_ob)
    print("drop_at counts", min_drop_step)
    print("drop examples", examples_drop[:8])
    print("deep persist", examples_persist_deep[:6])

if __name__ == "__main__":
    survey(200, 8)
