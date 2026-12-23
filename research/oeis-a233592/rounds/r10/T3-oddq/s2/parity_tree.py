"""Odd-q cap tree with 2-adic parity of affine digits.

Exact rationals only. Reuses the r03 A-fargap certificate rule (C2) and
records, on every child, the affine digit M(q) = a*q + (b-h).

A digit on q = s + t*n is D0 + t*Delta. Its 2-valuation is:
  constant  if Delta = 0 or v2(Delta) > v2(D0);
  variable  otherwise (the minimum is achieved, and higher values occur).

Run: py -X utf8 parity_tree.py
"""
from fractions import Fraction as F
from itertools import zip_longest
from math import floor, ceil, gcd


def v2(n):
    if n == 0:
        raise ValueError("v2(0)")
    n = abs(n)
    e = 0
    while n % 2 == 0:
        n //= 2
        e += 1
    return e


def sub(p, r):
    return [a - b for a, b in zip_longest(p, r, fillvalue=F(0))]


def prod(p, r):
    out = [F(0)] * (len(p) + len(r) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(r):
            out[i + j] += a * b
    return out


def affine(a, b):
    return [a, b - 2 * a, a]


def enclose(p, t):
    return sum(abs(c) * t**i for i, c in enumerate(p))


def shape(p, r, t):
    a = p[0] / r[0]
    b = 2 * a + (p[1] - a * (r[1] if len(r) > 1 else 0)) / r[0]
    rem = sub(p, prod(affine(a, b), r))
    assert rem[:2] == [0, 0]
    low = abs(r[0]) - enclose([0] + r[1:], t)
    assert low > 0
    e = t * enclose(rem[2:], t) / low
    bias = rem[2] * (1 if r[0] > 0 else -1)
    tail = enclose([0] + rem[3:], t)
    return a, b, -e if bias < tail else F(0), e if bias > -tail else F(0)


def coset(a, b, s, n, lo, hi):
    r = a * s + b
    d = (a * n).denominator
    for j in range(ceil((lo - r) * d), floor((hi - r) * d) + 1):
        h = r + F(j, d)
        k = j * pow((a * n).numerator, -1, d) % d
        yield h, s + k * n, n * d


def digit_form(a, b, h, s, n):
    """M(q) = a*q + (b-h) = D0 + t*Delta on q = s + t*n."""
    const = a * s + b - h
    delta = a * n
    assert const.denominator == 1 and delta.denominator == 1
    D0, Delta = const.numerator, delta.numerator
    if D0 == 0 and Delta == 0:
        kind = "zero"
        vmin = None
    elif Delta == 0 or (D0 != 0 and v2(Delta) > v2(D0)):
        kind = "constant"
        vmin = v2(D0)
    elif D0 == 0 or v2(Delta) < v2(D0):
        kind = "variable"
        vmin = v2(Delta)
    else:
        kind = "variable"
        vmin = v2(D0)
    return D0, Delta, kind, vmin


def visit(L, cutoff, depth, s, n, p, r, path, digits, parity_set):
    """parity_set: set of parities of v2(product of chosen digits) achievable
    for large q in the class. None means a zero digit (dead).
    """
    t = F(1, cutoff)
    a, b, el, eu = shape(p, r, t)
    B = cutoff / L - 2
    assert a > 0 and B > 0
    if len(path) == depth:
        yield {
            "kind": "interior",
            "s": s,
            "n": n,
            "path": path,
            "digits": digits,
            "parities": parity_set,
            "slope": 1 / a,
        }
        return
    for end in ([False, True] if len(path) >= 2 else [False]):
        f = 2 if end else 1
        lo = B / (f * B + 1) - eu
        hi = max(a * L / f, (a * cutoff + b + eu) / (f * B + 1)) - el
        if not path:
            lo = max(lo, F(2))
        for h, ss, nn in coset(a, b, s, n, lo, hi):
            D0, Delta, kind, vmin = digit_form(a, b, h, ss, nn)
            if kind == "zero" or (kind == "constant" and D0 == 0):
                continue
            if kind == "constant":
                child_par = {(pbit + vmin) % 2 for pbit in parity_set}
            else:
                # minimum and every larger valuation occur, so both parities
                # if the variable range is unbounded above; at least the min
                # parity, and the other parity unless Delta forces a ceiling.
                # On an infinite progression both parities occur whenever the
                # valuation is not constant.
                child_par = {0, 1}
            u = prod(affine(a, b - h), r)
            v = sub(p, u)
            assert v[0] == 0
            rec = (D0, Delta, kind, vmin, h)
            if not end:
                yield from visit(
                    L, cutoff, depth, ss, nn, u, v[1:], path + (h,), digits + (rec,), child_par
                )
            else:
                A, C, EL, EU = shape(u, v[1:], t)
                for z, sss, nnn in coset(A / 2, (C - 1) / 2, ss, nn, (-EU - 1 / (B + 1)) / 2, -EL / 2):
                    q0 = cutoff + (sss - cutoff) % nnn
                    _, _, ELL, EUU = shape(u, v[1:], F(1, q0))
                    if not -EUU - 1 / (q0 / L - 1) <= 2 * z <= -ELL:
                        continue
                    # b1 from 2*b1+1 = A*q + C - 2*z, so b1 = (A*q + C - 1)/2 - z
                    # z is the enumerated half-difference, constant on the class.
                    # b1 = (A/2)*q + (C-1)/2 - z, and the coset made this integral.
                    b1_a, b1_off = A / 2, (C - 1) / 2 - z
                    # Re-express on the refined class sss mod nnn.
                    # The coset yields z such that A/2*q + (C-1)/2 - z is the
                    # integer parameter; b1 equals that integer.
                    b1_D0 = A / 2 * sss + (C - 1) / 2 - z
                    b1_Delta = A / 2 * nnn
                    assert b1_D0.denominator == 1 and b1_Delta.denominator == 1
                    BD, BDel = b1_D0.numerator, b1_Delta.numerator
                    if BD == 0 and BDel == 0:
                        continue
                    if BDel == 0 or (BD != 0 and v2(BDel) > v2(BD)):
                        bkind, bv = "constant", v2(BD)
                        bpar = {(pbit + bv) % 2 for pbit in child_par}
                    else:
                        bkind, bv = "variable", v2(BDel if BD == 0 or v2(BDel) < v2(BD) else BD)
                        bpar = {0, 1}
                    yield {
                        "kind": "endpoint",
                        "s": sss,
                        "n": nnn,
                        "path": path + (h, 2 * z),
                        "digits": digits + (rec, ("b1", BD, BDel, bkind, bv)),
                        "parities": bpar,
                        "slope": 1 / a,
                        "N": len(path) + 2,
                    }


def summarize(L, cutoff, depth):
    rows = list(visit(L, cutoff, depth, 1, 2, [F(1), F(-1)], [F(1)], (), (), {0}))
    odd = [r for r in rows if 1 in r["parities"]]
    even_only = [r for r in rows if r["parities"] == {0}]
    both = [r for r in rows if r["parities"] == {0, 1}]
    return rows, odd, even_only, both


def c_prime_obstruction(t_minus_q):
    """If the last digit is q + t_minus_q, primes of c' dividing it are bounded.

    Returns a short description, not a proof object.
    """
    # t = q + r with r = 1-h negative. gcd(c, t) divides a fixed integer.
    return t_minus_q


def fixed_divisor(r):
    """gcd(c, q+r) divides a constant computed from c^2 u = q(q+4).

    q+r divides q(q+4) - (q+r)*linear + const, hence divides the constant
    remainder of q(q+4) at q = -r.
    """
    # q(q+4) at q = -r is (-r)(-r+4) = r(r-4)
    # More carefully: there exist polynomials such that
    # q(q+4) = (q+r)*Q(q) + r(r-4).
    # Check: (q+r)(q+4-r) = q(q+4) + r(4-r) - r q + r q wait
    # (q+r)(q+(4-r)) = q^2 + q(4-r+r) + r(4-r) = q^2 + 4q + r(4-r)
    # so q(q+4) = (q+r)(q+4-r) - r(4-r) = (q+r)(q+4-r) + r(r-4)
    # Thus if d | c and d | (q+r), then d^2 | q(q+4)*u/something.
    # Since c^2 u = q(q+4), d | c and d | (q+r) implies d^2 u divides? 
    # q(q+4) ≡ r(r-4) (mod q+r), so c^2 u ≡ r(r-4) (mod d).
    # If d | c then d | r(r-4), provided gcd(d, u)=1 which holds because
    # u is the squarefree kernel and shares no prime with c.
    return abs(r * (r - 4))


def main():
    print("fixed_divisor checks")
    # h=2 => t=q-1=q+(-1), r=-1, |r(r-4)|=5
    assert fixed_divisor(-1) == 5
    # h=3 => t=q-2, r=-2, |(-2)(-6)|=12
    assert fixed_divisor(-2) == 12
    # h=4 => t=q-3, r=-3, |(-3)(-7)|=21
    assert fixed_divisor(-3) == 21

    configs = [
        (F(13, 4), 10000, 5),
        (F(4), 10000, 4),
        (F(4), 10000, 3),
    ]
    for L, cutoff, depth in configs:
        rows, odd, even_only, both = summarize(L, cutoff, depth)
        n_end = sum(r["kind"] == "endpoint" for r in rows)
        n_int = sum(r["kind"] == "interior" for r in rows)
        print(
            f"L={L} depth={depth}: nodes={len(rows)} interior={n_int} endpoint={n_end} "
            f"odd_possible={len(odd)} even_only={len(even_only)} both={len(both)}"
        )
        # Group odd-possible interiors by residue, keep a compact list.
        shown = 0
        for r in odd:
            if shown >= 12:
                break
            digs = []
            for d in r["digits"]:
                if d[0] == "b1":
                    digs.append(f"b1 {d[3]} v>={d[4]} D0={d[1]} Del={d[2]}")
                else:
                    digs.append(f"h={d[4]} {d[2]} v>={d[3]} D0={d[0]} Del={d[1]}")
            print(
                f"  {r['kind']} q={r['s']} mod {r['n']} par={sorted(r['parities'])} "
                f"N={r.get('N', '?')} path={r['path']}"
            )
            for line in digs:
                print(f"    {line}")
            shown += 1
        if len(odd) > shown:
            print(f"  ... {len(odd) - shown} further odd-possible nodes")

    print("ALL_TREE_DONE")


if __name__ == "__main__":
    main()
