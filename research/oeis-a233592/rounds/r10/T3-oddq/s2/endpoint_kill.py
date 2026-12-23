"""Reconstruct odd endpoint words and test the chain norm.

An endpoint of the cap tree forces every digit b_1..b_{N-1} to be affine
in q. The word comes from an integer radicand only if N(2 x_1 + 1) = 1.
That norm, cleared of denominators, is a polynomial in q. A nonzero
polynomial kills all but finitely many q in the class.
"""
from fractions import Fraction as F
from itertools import zip_longest
from math import floor, ceil, gcd


def v2(n):
    n = abs(n)
    e = 0
    while n and n % 2 == 0:
        n //= 2
        e += 1
    return e if n or e else 10**9


# polynomials as tuples of Fraction, low degree first
def P(*cs):
    cs = tuple(F(c) for c in cs)
    while len(cs) > 1 and cs[-1] == 0:
        cs = cs[:-1]
    return cs


def padd(a, b):
    return P(*[x + y for x, y in zip_longest(a, b, fillvalue=F(0))])


def psub(a, b):
    return padd(a, P(*[-c for c in b]))


def pmul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return P(*out)


def pscale(a, s):
    return P(*[c * s for c in a])


def peval(a, q):
    acc = F(0)
    p = F(1)
    for c in a:
        acc += c * p
        p *= q
    return acc


# rational functions num/den
def R(num, den=P(1)):
    return (num, den)


def radd(a, b):
    return (padd(pmul(a[0], b[1]), pmul(b[0], a[1])), pmul(a[1], b[1]))


def rsub(a, b):
    return radd(a, (pscale(b[0], F(-1)), b[1]))


def rmul(a, b):
    return (pmul(a[0], b[0]), pmul(a[1], b[1]))


def rdiv(a, b):
    return (pmul(a[0], b[1]), pmul(a[1], b[0]))


def rnorm(a):
    """Return (num, den) of the rational, content-reduced, den leading > 0."""
    num, den = a
    # evaluate content via integer primitive parts after clearing
    def content(poly):
        dens = 1
        for c in poly:
            dens = dens * c.denominator // gcd(dens, c.denominator) if False else None
        # lcm of denominators
        from math import lcm
        L = 1
        for c in poly:
            L = lcm(L, c.denominator)
        ints = [c.numerator * (L // c.denominator) for c in poly]
        g = 0
        for z in ints:
            g = gcd(g, abs(z))
        if g == 0:
            g = 1
        return L, g, ints

    # Cross-cancel by evaluating gcd of integer polynomials is heavy.
    # Reduce by dividing num and den by their rational content and by
    # checking a few integer values' gcd. Exact reduction: polynomial gcd.
    return poly_gcd_reduce(num, den)


def poly_gcd_reduce(num, den):
    from math import lcm

    def to_int(poly):
        L = 1
        for c in poly:
            L = lcm(L, c.denominator)
        ints = [c.numerator * (L // c.denominator) for c in poly]
        g = 0
        for z in ints:
            g = gcd(g, abs(z))
        g = g or 1
        ints = [z // g for z in ints]
        if ints and ints[-1] < 0:
            ints = [-z for z in ints]
            g = -g
        return ints, F(g, L)

    ni, ns = to_int(num)
    di, ds = to_int(den)

    def pgcd(a, b):
        def trim(v):
            while len(v) > 1 and v[-1] == 0:
                v = v[:-1]
            return v
        a, b = trim(list(a)), trim(list(b))
        if len(a) < len(b):
            a, b = b, a
        while any(b):
            # exact pseudo-division
            b = trim(b)
            a = trim(a)
            if len(b) == 1 and b[0] == 0:
                break
            if len(a) < len(b):
                a, b = b, a
                continue
            # multiply a by leading(b), subtract
            lb, la = b[-1], a[-1]
            shift = len(a) - len(b)
            na = [0] * (shift) + [lb * x for x in a] if False else [lb * x for x in a]
            # actually scale a by lb and b-term by la
            na = [lb * x for x in a]
            for i, x in enumerate(b):
                na[i + shift] -= la * x
            # content
            g = 0
            for z in na:
                g = gcd(g, abs(z))
            g = g or 1
            a = [z // g for z in na]
            a, b = b, trim(a)
        return trim(a)

    g = pgcd(ni, di)
    def div(a, g):
        # exact division
        g = g[:]
        a = a[:]
        out = [0] * (len(a) - len(g) + 1)
        for k in range(len(out) - 1, -1, -1):
            out[k] = a[k + len(g) - 1] // g[-1]
            for i, x in enumerate(g):
                a[k + i] -= out[k] * x
        return out
    if any(g) and not (len(g) == 1 and g[0] == 0):
        ni, di = div(ni, g), div(di, g)
    # back to Fraction polys; signs
    if di and di[-1] < 0:
        ni = [-z for z in ni]
        di = [-z for z in di]
    return P(*[F(z) for z in ni]), P(*[F(z) for z in di])


def sub(p, r):
    return [a - b for a, b in zip_longest(p, r, fillvalue=F(0))]


def prod(p, r):
    out = [F(0)] * (len(p) + len(r) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(r):
            out[i + j] += a * b
    return out


def affine_poly(a, b):
    return [a, b - 2 * a, a]


def enclose(p, t):
    return sum(abs(c) * t**i for i, c in enumerate(p))


def shape(p, r, t):
    a = p[0] / r[0]
    b = 2 * a + (p[1] - a * (r[1] if len(r) > 1 else 0)) / r[0]
    rem = sub(p, prod(affine_poly(a, b), r))
    assert rem[:2] == [0, 0]
    low = abs(r[0]) - enclose([0] + r[1:], t)
    assert low > 0
    e = t * enclose(rem[2:], t) / low
    bias = rem[2] * (1 if r[0] > 0 else -1)
    tail = enclose([0] + rem[3:], t)
    return a, b, -e if bias < tail else F(0), e if bias > -tail else F(0)


def coset(a, b, s, n, lo, hi):
    r0 = a * s + b
    d = (a * n).denominator
    for j in range(ceil((lo - r0) * d), floor((hi - r0) * d) + 1):
        h = r0 + F(j, d)
        k = j * pow((a * n).numerator, -1, d) % d
        yield h, s + k * n, n * d


def collect_endpoints(L, cutoff, max_path):
    """Endpoints with interior path length in 4..max_path (so N=6..max_path+2)."""
    found = []

    def rec(s, n, p, r, path, aff):
        if len(path) > max_path:
            return
        t = F(1, cutoff)
        a, b, el, eu = shape(p, r, t)
        B = cutoff / L - 2
        if len(path) == max_path:
            return
        for end in ([False, True] if len(path) >= 2 else [False]):
            f = 2 if end else 1
            lo = B / (f * B + 1) - eu
            hi = max(a * L / f, (a * cutoff + b + eu) / (f * B + 1)) - el
            if not path:
                lo = max(lo, F(2))
            for h, ss, nn in coset(a, b, s, n, lo, hi):
                # digit M = a*q + (b-h) = slope_coeff * q + offset
                digit = (P(b - h, a), P(1))  # (offset + a*q) / 1
                u = prod(affine_poly(a, b - h), r)
                v = sub(p, u)
                assert v[0] == 0
                if not end:
                    if len(path) + 1 <= max_path:
                        rec(ss, nn, u, v[1:], path + (h,), aff + (digit,))
                elif len(path) >= 4:
                    A, C, EL, EU = shape(u, v[1:], t)
                    for z, sss, nnn in coset(
                        A / 2, (C - 1) / 2, ss, nn, (-EU - 1 / (B + 1)) / 2, -EL / 2
                    ):
                        q0 = cutoff + (sss - cutoff) % nnn
                        _, _, ELL, EUU = shape(u, v[1:], F(1, q0))
                        if not -EUU - 1 / (q0 / L - 1) <= 2 * z <= -ELL:
                            continue
                        # b1 = A/2 * q + (C-1)/2 - z
                        b1 = (P((C - 1) / 2 - z, A / 2), P(1))
                        found.append(
                            {
                                "s": sss,
                                "n": nnn,
                                "N": len(path) + 2,
                                "path": path + (h, 2 * z),
                                "digits_back": aff + (digit,),  # b_{N-1}, b_{N-2}, ... 
                                "b1": b1,
                            }
                        )

    rec(1, 2, [F(1), F(-1)], [F(1)], (), ())
    return found


def chain_poly(ep):
    """Build N(2x_1+1) - 1 as a rational function, from the affine word.

    Digits in forward order b1, b2, ..., b_{N-1}, then tail q.
    x_N = (q + S)/2.
    x_i = b_i (1 + 1/x_{i+1}).
    Represent x = (p + r S) with p, r rational functions.
    """
    # backward digits are b_{N-1}, b_{N-2}, ..., b_{N-k}
    # b1 is separate. Forward: b1, then reverse of the interior digits? 
    # path length k means digits b_{N-1} ... b_{N-k} = b_2 ... wait.
    # N = k+2, digits chosen walking back: b_{N-1}, b_{N-2}, ..., b_2, and b1 from endpoint.
    # So forward word is b1, b2, ..., b_{N-1} = b1 + reverse(digits_back).
    back = ep["digits_back"]  # each is (num, den) affine, order b_{N-1} ... b_2
    b1 = ep["b1"]
    forward = [b1] + list(reversed(back))
    # x_N = (q + S)/2 = (q/2) + (1/2) S
    # Use pair of rational functions (coeff of 1, coeff of S)
    one = R(P(1))
    half = R(P(F(1, 2)))
    q = R(P(0, 1))
    # x = p + r S
    p = rmul(half, q)
    r = half
    for b in reversed(forward):
        # going backward: we currently have x_{i+1}, want x_i = b (1 + 1/x_{i+1})
        # 1/x = (p - r S) / (p^2 - r^2 S^2), S^2 = q(q+4)
        S2 = rmul(q, radd(q, R(P(4))))
        norm = rsub(rmul(p, p), rmul(rmul(r, r), S2))
        # 1/x = (p - r S) / norm
        inv_p = rdiv(p, norm)
        inv_r = rdiv((pscale(r[0], -1), r[1]), norm)
        # 1 + 1/x
        inv_p = radd(inv_p, one)
        # times b
        p = rmul(b, inv_p)
        r = rmul(b, inv_r)
    # N(2x+1) = (2p+1)^2 - 4 r^2 S^2
    two_p = radd(rmul(R(P(2)), p), one)
    S2 = rmul(q, radd(q, R(P(4))))
    four_r2 = rmul(R(P(4)), rmul(r, r))
    norm = rsub(rmul(two_p, two_p), rmul(four_r2, S2))
    # want norm = 1, so norm - 1 = 0
    diff = rsub(norm, one)
    return rnorm(diff[0]), rnorm(diff[1]) if False else poly_gcd_reduce(*diff)


def main():
    L = F(4)
    print("collecting N=6 endpoints, L=4, q>=10000")
    eps = collect_endpoints(L, 10000, 4)
    # max_path=4 means we stop recursion at path length 4, and endpoints
    # are emitted when len(path)>=4 before adding h. When len(path)==4 we
    # return before the endpoint test. So this collects endpoints from
    # path length exactly... wait, the function returns when len(path)==max_path
    # BEFORE testing endpoint. So max_path=5 collects endpoints at path length 4.
    print("count with max_path=4 (likely 0 endpoints)", len(eps))
    eps = collect_endpoints(L, 10000, 5)
    print("endpoints", len(eps))
    for ep in eps:
        num, den = chain_poly(ep)
        print(
            f"N={ep['N']} q={ep['s']} mod {ep['n']} "
            f"normpoly deg {len(num)-1} den deg {len(den)-1} "
            f"num0={num[:3]} nonzero={any(num)}"
        )
        # evaluate at the least q>=10000 in the class and two more
        fails = 0
        for t in range(3):
            q = ep["s"] + t * ep["n"]
            if q < 10000:
                q += ((10000 - q + ep["n"] - 1) // ep["n"]) * ep["n"]
            val = peval(num, q) / peval(den, q)
            print(f"  q={q} norm-1={val}")
            if val != 0:
                fails += 1
        print(f"  failures {fails}/3")


if __name__ == "__main__":
    main()
