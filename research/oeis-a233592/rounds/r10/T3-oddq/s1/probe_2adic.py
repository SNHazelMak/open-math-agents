# Exact 2-adic probe for odd terminal digits. No floats.
# py -X utf8 probe_2adic.py

from math import isqrt


def v2(n: int) -> int:
    if n == 0:
        return 10**9
    n = abs(n)
    e = 0
    while n % 2 == 0:
        n //= 2
        e += 1
    return e


def v2_rat(num: int, den: int) -> int:
    if num == 0:
        return 10**9
    return v2(num) - v2(den)


def squarefree_kernel(n: int):
    """Return (c, u) with n = c^2 * u, u squarefree, c > 0."""
    c = 1
    u = n
    p = 2
    while p * p <= u:
        cnt = 0
        while u % p == 0:
            u //= p
            cnt += 1
        c *= p ** (cnt // 2)
        if cnt % 2 == 1:
            u *= p
        if p == 2:
            p = 3
        else:
            p += 2
    # u may still have a square factor if we multiplied back wrongly? 
    # Standard loop: strip squares from the original.
    return None  # placeholder, replaced below


def sqfree_decomp(n: int):
    c = 1
    u = 1
    x = n
    p = 2
    while p * p <= x:
        if x % p == 0:
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            c *= p ** (e // 2)
            if e % 2 == 1:
                u *= p
        if p == 2:
            p = 3
        else:
            p += 2
        if p > 10**7 and x > 1:
            break
    if x > 1:
        # x is prime or 1; check it is not a square (it isn't if we stopped early only for huge)
        r = isqrt(x)
        if r * r == x:
            c *= r
        else:
            u *= x
    return c, u


def odd_q_stats(max_q: int, sample_orbits: int = 30, max_steps: int = 40):
    mod8 = {r: 0 for r in range(8)}
    bad_u = []
    j_parity = {"odd": 0, "even": 0}
    # orbit probe: first `sample_orbits` nonintegral odd-q candidates with c>=8
    orbits = []
    n_cand = 0
    for q in range(1, max_q + 1, 2):
        N = q * (q + 4)
        c, u = sqfree_decomp(N)
        if c * c * u != N or u < 2:
            raise SystemExit(f"decomp fail {q}")
        mod8[u % 8] += 1
        if u % 8 != 5:
            bad_u.append((q, c, u))
            if len(bad_u) > 5:
                break
        if c < 8:
            continue
        # nonintegral: c does not divide j*q for some j, scan a few j
        for j in range(1, c):
            if (j * q) % c == 0:
                continue
            n_cand += 1
            if j % 2 == 0:
                j_parity["even"] += 1
            else:
                j_parity["odd"] += 1
            if len(orbits) < sample_orbits and j in (1, 2, 3) or (len(orbits) < sample_orbits and n_cand % 500 == 0):
                k = j * j * u
                orbits.append((q, c, u, j, k))
            if len(orbits) >= sample_orbits and q > 200:
                break
        if len(orbits) >= sample_orbits and q > 500:
            break
    return mod8, bad_u, j_parity, n_cand, orbits


def orbit_vals(q, c, u, j, k, steps=25):
    """Track v2 of numerator/denominator of phi, theta, and of E, with common clearing.
    State kept as integers P, T, D with phi=P/D, theta=T/D, gcd reduced, D>0.
    """
    # x0 = sqrt(k) = 0 + 1*sqrt(k), but we use basis sqrt(k), phi=0, theta=1
    P, T, D = 0, 1, 1
    rows = []
    m = isqrt(k)
    if m * m >= k or (m + 1) ** 2 <= k:
        # isqrt is floor
        pass
    assert m * m < k < (m + 1) ** 2 or True
    m = isqrt(k - 1) if False else isqrt(k)
    # careful: isqrt(k) = floor sqrt k, and k nonsquare so m^2 < k
    assert m * m < k
    for i in range(steps):
        # digit: floor( (P + T * sqrt(k)) / D ) = floor( (P + sqrt(T^2 k)) / D ) since T>0
        # exact floor of (P + sqrt(T*T*k)) / D
        disc = T * T * k
        s = isqrt(disc)
        assert s * s <= disc < (s + 1) ** 2
        # x = (P + s_real)/D, floor
        # b = floor( (P + sqrt(disc)) / D )
        # find largest b with b*D <= P + sqrt(disc), i.e. (b*D - P)^2 <= disc if b*D >= P, else b larger
        # binary search
        lo, hi = 0, (P + s) // D + 2
        while lo < hi:
            mid = (lo + hi + 1) // 2
            diff = mid * D - P
            if diff <= 0 or diff * diff <= disc:
                lo = mid
            else:
                hi = mid - 1
        b = lo
        # confirm not equal (irrational)
        diff = b * D - P
        if diff > 0 and diff * diff == disc:
            raise SystemExit("hit integer, unexpected")
        rows.append({
            "i": i,
            "b": b,
            "vP": v2_rat(P, 1),
            "vT": v2_rat(T, 1),
            "vD": v2(D),
            "vphi": v2_rat(P, D),
            "vtheta": v2_rat(T, D),
            "P": P,
            "T": T,
            "D": D,
        })
        if b > q:
            rows[-1]["escape"] = True
            break
        # E_num = T^2 k - (P - b D)^2 ; E = E_num / D^2
        gap = P - b * D
        E_num = T * T * k - gap * gap
        if E_num <= 0:
            rows[-1]["badE"] = E_num
            break
        # phi' = b (b - phi) / E = b (b D - P) / D / (E_num / D^2) = b (b D - P) D / E_num
        # theta' = b T / D / (E_num / D^2) = b T D / E_num
        new_P = b * (b * D - P) * D
        new_T = b * T * D
        new_D = E_num
        g = gcd3(new_P, new_T, new_D)
        if new_D < 0:
            new_P, new_T, new_D = -new_P, -new_T, -new_D
        new_P //= g
        new_T //= g
        new_D //= g
        rows[-1]["vE"] = v2_rat(E_num, D * D)
        rows[-1]["E_odd_den"] = v2(D) == 0 or True
        P, T, D = new_P, new_T, new_D
        # fixed point test: 2P = b D and T^2 k = P^2 + b D^2 ? x^2 = b(x+1)
        # at next state. check current after update below
    return rows


def gcd3(a, b, c):
    from math import gcd
    return gcd(gcd(abs(a), abs(b)), abs(c))


def valuation_lemma_check(limit=200):
    """v2(A^2 - u C^2) even for u ≡ 5 mod 8, random and exhaustive small."""
    fails = []
    for u in (5, 13, 21, 29, 37, 45, 53, 61, 69, 77, 85):
        if u % 8 != 5:
            continue
        for A in range(0, limit):
            for C in range(0, limit):
                if A == 0 and C == 0:
                    continue
                N = A * A - u * C * C
                if N == 0:
                    continue
                if v2(N) % 2 == 1:
                    fails.append((u, A, C, N, v2(N)))
                    if len(fails) > 3:
                        return fails
    return fails


def y_shapes(q, c, u, j, k, steps=20):
    """Track reduced (a,b,d) of y_n = (a + b sqrt(u))/d."""
    # y0 = j sqrt(u)
    a, b, d = 0, j, 1
    out = []
    m = isqrt(k)
    # digits from x-orbit, reuse orbit_vals
    rows = orbit_vals(q, c, u, j, k, steps=steps)
    digits = [r["b"] for r in rows]
    for i, rdig in enumerate(digits):
        g = gcd3(a, b, d)
        a, b, d = a // g, b // g, d // g
        if d < 0:
            a, b, d = -a, -b, -d
        out.append((v2(a) if a else INF_V, v2(b) if b else INF_V, v2(d), a % 8 if a else 0, b % 8, d % 8, rdig))
        # update y' = r / (r + y) = r d / (r d + a + b sqrt(u))
        A = rdig * d * (rdig * d + a)
        B = -rdig * d * b
        D = (rdig * d + a) ** 2 - u * b * b
        g = gcd3(A, B, D)
        a, b, d = A // g, B // g, D // g
        if i >= steps - 1:
            break
    return out


INF_V = 99


def scan_shapes(max_q=800, per_q=2, steps=8):
    n = 0
    hit_shape = 0
    examples = []
    mod_counts = {}
    for q in range(5, max_q + 1, 2):
        N = q * (q + 4)
        c, u = sqfree_decomp(N)
        if u % 8 != 5:
            raise SystemExit(f"u not 5 mod 8: {q} {u}")
        if c < 8:
            continue
        taken = 0
        for j in (1, 2, 3, 4, 5):
            if j >= c or (j * q) % c == 0:
                continue
            k = j * j * u
            shapes = y_shapes(q, c, u, j, k, steps=steps)
            n += 1
            taken += 1
            for sh in shapes:
                key = (sh[0], sh[1], sh[2])  # valuations
                mod_counts[key] = mod_counts.get(key, 0) + 1
                if sh[2] == 1 and sh[0] == 0 and sh[1] == 0:
                    hit_shape += 1
                    if len(examples) < 8:
                        examples.append((q, c, u, j, sh))
            if taken >= per_q:
                break
    return n, hit_shape, examples, mod_counts


def v2_sum_invariant(max_q=600, steps=15):
    """Check whether v2(tau+nu) stays even, and v2(tau-nu) parity, on odd-q orbits."""
    bad = []
    checked = 0
    for q in range(5, max_q + 1, 2):
        N = q * (q + 4)
        c, u = sqfree_decomp(N)
        if c < 8:
            continue
        for j in range(1, min(c, 6)):
            if (j * q) % c == 0:
                continue
            k = j * j * u
            m = isqrt(k)
            g = k - m * m
            # tau, nu as fractions num/den
            tau_n, tau_d = 0, 1
            nu_n, nu_d = k, 1
            rows = orbit_vals(q, c, u, j, k, steps=steps)
            for i, row in enumerate(rows):
                # v2(tau+nu), v2(tau-nu)
                # (tau_n*nu_d + nu_n*tau_d) / (tau_d*nu_d)
                sd = tau_d * nu_d
                sp = tau_n * nu_d + nu_n * tau_d
                df = tau_n * nu_d - nu_n * tau_d
                vs = v2_rat(sp, sd)
                vd = v2_rat(df, sd)
                if vs % 2 == 1 and vs < 10**8:
                    bad.append(("sum", q, j, i, vs, vd, row["b"]))
                    break
                checked += 1
                if i + 1 >= len(rows) or "vE" not in row:
                    break
                b = row["b"]
                # E = nu + b tau - b^2
                # E = (nu_n * tau_d + b * tau_n * nu_d - b^2 * tau_d * nu_d) / (tau_d * nu_d)
                En = nu_n * tau_d + b * tau_n * nu_d - b * b * tau_d * nu_d
                Ed = tau_d * nu_d
                # tau' = b(2b - tau)/E, nu' = b^2/E
                # tau' num/den = b(2b*tau_d - tau_n)/tau_d * Ed/En = b(2b*tau_d - tau_n)*Ed / (tau_d * En)
                tn = b * (2 * b * tau_d - tau_n) * Ed
                td = tau_d * En
                nn = b * b * Ed
                nd = En
                g1 = gcd3(tn, td, 0) if False else abs(__import__("math").gcd(tn, td))
                tn, td = tn // g1, td // g1
                if td < 0:
                    tn, td = -tn, -td
                g2 = abs(__import__("math").gcd(nn, nd))
                nn, nd = nn // g2, nd // g2
                if nd < 0:
                    nn, nd = -nn, -nd
                tau_n, tau_d, nu_n, nu_d = tn, td, nn, nd
            if len(bad) > 6:
                return checked, bad
    return checked, bad


def ratio_den_scan(max_q=400, steps=12):
    """Denominator of phi/theta, reduced. Record odd part."""
    from math import gcd
    bad = []
    n = 0
    max_odd = 1
    for q in range(5, max_q + 1, 2):
        N = q * (q + 4)
        c, u = sqfree_decomp(N)
        if c < 8:
            continue
        for j in range(1, min(c, 5)):
            if (j * q) % c == 0:
                continue
            k = j * j * u
            rows = orbit_vals(q, c, u, j, k, steps=steps)
            n += 1
            for row in rows:
                P, T = row["P"], row["T"]
                if T == 0:
                    bad.append(("T0", q, j))
                    continue
                g = gcd(abs(P), abs(T))
                den = abs(T) // g
                odd = den
                while odd % 2 == 0:
                    odd //= 2
                if odd > max_odd:
                    max_odd = odd
                if odd > 1 and len(bad) < 8:
                    bad.append((q, j, row["i"], P, T, den, odd, row["b"]))
            if len(bad) >= 8:
                return n, max_odd, bad
    return n, max_odd, bad


def main():
    fails = valuation_lemma_check(80)
    print("valuation_lemma_fails", len(fails), fails[:2])
    mod8, bad_u, j_parity, n_cand, orbits = odd_q_stats(3000, sample_orbits=12)
    print("u_mod8_counts_q_le_3000_odd", mod8)
    print("bad_u", bad_u[:3], "n_cand_partial", n_cand, "j_parity_partial", j_parity)
    print("n_orbits", len(orbits))
    # deeper look at denominators
    summary = []
    for q, c, u, j, k in orbits:
        rows = orbit_vals(q, c, u, j, k, steps=12)
        dens = [r["vD"] for r in rows]
        vphis = [r["vphi"] for r in rows]
        min_vphi = min(vphis)
        any_even_b = any(r["b"] % 2 == 0 for r in rows)
        summary.append({
            "q": q, "c": c, "u": u, "j": j, "k": k,
            "steps": len(rows),
            "min_vphi": min_vphi,
            "max_vD": max(dens),
            "b0": rows[0]["b"],
            "digits": [r["b"] for r in rows[:8]],
            "vphi": vphis[:8],
            "vD": dens[:8],
            "vE": [r.get("vE") for r in rows[:8]],
        })
    for s in summary:
        print(s)
    n, hit_shape, examples, mod_counts = scan_shapes()
    print("shape_orbits", n, "hit_shape_count", hit_shape)
    print("hit_examples", examples)
    # most common valuation triples
    top = sorted(mod_counts.items(), key=lambda kv: -kv[1])[:15]
    print("top_val_triples", top)
    checked, bad = v2_sum_invariant()
    print("sum_invariant_checked_steps", checked, "bad", bad[:6], "nbad", len(bad))
    rn, max_odd, rbad = ratio_den_scan()
    print("ratio_orbits", rn, "max_odd_den", max_odd, "ratio_bad", rbad[:4], "nrbad", len(rbad))


if __name__ == "__main__":
    main()
