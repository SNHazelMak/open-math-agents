# Exact probes for global lemmas. Integer / Fraction only.
from math import isqrt, gcd
from fractions import Fraction as F

def vp(x, p):
    if x == 0:
        return 10**9
    v = 0
    n, d = x.numerator, abs(x.denominator)
    n = abs(n)
    while n % p == 0:
        n //= p
        v += 1
    while d % p == 0:
        d //= p
        v -= 1
    return v

def step_form(A, B, C):
    # A x^2 = B x + C, D = B^2+4AC, floor = (B+isqrt(D))//(2A)
    D = B * B + 4 * A * C
    w = (B + isqrt(D)) // (2 * A)
    A2 = C + B * w - A * w * w
    B2 = w * (2 * A * w - B)
    C2 = A * w * w
    g = gcd(gcd(abs(A2), abs(B2)), abs(C2))
    return w, A2 // g, B2 // g, C2 // g, D

def sq_mul_sf(n):
    c = 1
    u = 1
    m = n
    p = 2
    while p * p <= m:
        if m % p == 0:
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            c *= p ** (e // 2)
            if e % 2:
                u *= p
        if p == 2:
            p = 3
        else:
            p += 2
    if m > 1:
        # m may still have a square factor if we stopped early? p*p > original m's unfactored part
        # check square
        r = isqrt(m)
        if r * r == m:
            c *= r
        else:
            u *= m
    return c, u

def probe_2adic(kmax=400, steps=12):
    odd_delta = 0
    neg = 0
    examples = []
    checked = 0
    for k in range(2, kmax):
        a = isqrt(k)
        if a * a == k:
            continue
        phi, th = F(0), F(1)
        prev = 0
        for i in range(steps):
            d = phi.denominator * th.denominator // gcd(phi.denominator, th.denominator)
            n1 = int(phi * d)
            n2 = int(th * d)
            s = isqrt(n2 * n2 * k)
            # careful: n1 + n2*sqrt(k) could be negative? n2>0, n1 may be neg
            # floor((n1 + n2 sqrt k)/d)
            w = (n1 + s) // d
            # if n2*sqrt is just below an integer and n1 negative, isqrt is fine for positive n2
            E = th * th * k - (phi - w) ** 2
            if E == 0:
                break
            phi, th = -w * (phi - w) / E, w * th / E
            v = vp(th, 2)
            if (v - prev) % 2 != 0:
                odd_delta += 1
                if len(examples) < 6:
                    examples.append((k, i + 1, w, prev, v))
            if v < 0:
                neg += 1
            prev = v
            checked += 1
    print("2adic_all", "odd_delta", odd_delta, "neg_steps", neg, "steps", checked, "ex", examples)

def probe_odd_q(qmax=800, steps=8):
    # parity of v2(theta) vs target -1-v2(j); count odd deltas on candidate orbits
    odd_delta = 0
    parity_mismatch = 0
    parity_match = 0
    reached_target_val = 0
    hit = 0
    deep = []
    n_cand = 0
    for q in range(3, qmax, 2):
        c, u = sq_mul_sf(q * (q + 4))
        if u == 1:
            continue
        # confirm
        if c * c * u != q * (q + 4):
            raise SystemExit("decomp fail")
        if u % 8 != 5 and u % 8 != 1 and u % 8 != 3:
            pass
        for j in range(1, c):
            if (j * q) % c == 0:
                continue
            n_cand += 1
            k = j * j * u
            a = isqrt(k)
            phi, th = F(0), F(1)
            prev = 0
            target = vp(F(c, 2 * j), 2)
            saw_odd = False
            max_depth = 0
            escaped = False
            for i in range(steps):
                d = phi.denominator * th.denominator // gcd(phi.denominator, th.denominator)
                n1 = int(phi * d)
                n2 = int(th * d)
                s = isqrt(n2 * n2 * k)
                w = (n1 + s) // d
                if w > q:
                    escaped = True
                    break
                # fixed point?
                # x^2 = w(x+1) iff 2 phi = w and th^2 k = phi^2 + w? use fractions
                E = th * th * k - (phi - w) ** 2
                if E == 0:
                    break
                # check exact fixed point before update: 2*phi == w and th^2 * k == phi*(phi+w) wait
                # x = phi + th sqrt k, x^2 = w(x+1)
                # phi^2 + th^2 k + 2 phi th sqrt k = w phi + w + w th sqrt k
                if 2 * phi * th == w * th and phi * phi + th * th * k == w * phi + w:
                    hit += 1
                    print("HIT", q, j, c, u, i, w)
                    break
                phi, th = -w * (phi - w) / E, w * th / E
                v = vp(th, 2)
                if (v - prev) % 2:
                    odd_delta += 1
                    saw_odd = True
                if v == target:
                    reached_target_val += 1
                prev = v
                max_depth = i + 1
            v1 = None
            # recompute v at i=1 only for parity compare
            # theta_1 = a/g
            g = k - a * a
            if g > 0:
                v1 = vp(F(a, g), 2)
                if (v1 - target) % 2:
                    parity_mismatch += 1
                else:
                    parity_match += 1
            if (not escaped) and max_depth >= steps - 1 and len(deep) < 8:
                deep.append((q, j, c, u, k, v1, target))
    print("oddq", "cands", n_cand, "odd_delta", odd_delta, "mismatch", parity_mismatch,
          "match", parity_match, "reached_val", reached_target_val, "hits", hit, "deep", deep)

def probe_eta(kmax=250, steps=10):
    # primes of g_bad in denominator of eta = rho*x+1
    persist = 0
    die = 0
    die_ex = []
    for k in range(2, kmax):
        a = isqrt(k)
        if a * a == k:
            continue
        g = k - a * a
        if g == 0 or (2 * a * a) % g == 0:
            continue
        g_bad = g // gcd(g, 2 * a * a)
        if g_bad == 1:
            continue
        # prime factors
        ps = []
        m = g_bad
        p = 2
        while p * p <= m:
            if m % p == 0:
                ps.append(p)
                while m % p == 0:
                    m //= p
            p += 1 if p == 2 else 2
        if m > 1:
            ps.append(m)
        A, B, C = g, 2 * a * a, a * a
        gg = gcd(gcd(A, B), C)
        A, B, C = A // gg, B // gg, C // gg
        alive = {p: True for p in ps}
        for i in range(steps):
            # eta = (2*A*C + B*B + B*sqrt(D)) / (2*A*C)
            # denom rational part after writing sqrt(D)=m sqrt(k): need D = m^2 * k
            D = B * B + 4 * A * C
            if D % k != 0:
                # not a square times k?
                die += 1
                if len(die_ex) < 4:
                    die_ex.append(("D/k not int", k, i, D, k))
                alive = {}
                break
            quot = D // k
            r = isqrt(quot)
            if r * r != quot:
                die += 1
                if len(die_ex) < 4:
                    die_ex.append(("D/k not square", k, i, quot))
                alive = {}
                break
            # eta = (2AC+B^2)/(2AC) + (B r /(2AC)) sqrt(k)
            den = 2 * A * C
            num_r = 2 * A * C + B * B
            num_s = B * r
            g2 = gcd(gcd(abs(num_r), abs(num_s)), abs(den))
            den //= g2
            for p in list(alive):
                if den % p != 0:
                    alive[p] = False
            w, A, B, C, _ = step_form(A, B, C)
        if alive and any(alive.values()):
            persist += 1
        else:
            die += 1
            if len(die_ex) < 8 and ps:
                die_ex.append((k, ps, {p: alive.get(p) for p in ps}))
    print("eta", "persist_some_prime", persist, "die", die, "ex", die_ex[:6])

def probe_disc(kmax=200, steps=8):
    bad = 0
    ok = 0
    for k in range(2, kmax):
        a = isqrt(k)
        if a * a == k:
            continue
        g = k - a * a
        A, B, C = 1, 0, k  # x^2 = k, so A=1,B=0,C=k? A x^2 = B x + C => x^2 = k
        for i in range(steps):
            D = B * B + 4 * A * C
            if D % k != 0 or isqrt(D // k) ** 2 != D // k:
                bad += 1
                print("disc fail", k, i, A, B, C, D)
                break
            else:
                ok += 1
            w, A, B, C, _ = step_form(A, B, C)
    print("disc", "ok", ok, "bad", bad)

if __name__ == "__main__":
    probe_disc()
    probe_2adic()
    probe_odd_q()
    probe_eta()
