"""Check strict positivity of the explicit classical six-MUB witness."""

from fractions import Fraction as Q
from math import isqrt


def point(x):
    return Q(x), Q(x)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def neg(a):
    return -a[1], -a[0]


def sub(a, b):
    return add(a, neg(b))


def mul(a, b):
    t = [x * y for x in a for y in b]
    return min(t), max(t)


def scale(a, x):
    return mul(a, point(x))


def sqrt(a):
    n = 10**12
    assert a[0] >= 0
    # The integer square root of floor(x*n**2) equals floor(n*sqrt(x)).
    lo, hi = [isqrt(x.numerator * n**2 // x.denominator) for x in a]
    return Q(lo, n), Q(hi + 1, n)


def cmul(a, b):
    return (sub(mul(a[0], b[0]), mul(a[1], b[1])),
            add(mul(a[0], b[1]), mul(a[1], b[0])))


def run():
    s = sqrt(point(Q(1, 26)))
    a = scale(sub(point(1), s), Q(1, 5))
    b = scale(add(point(1), scale(s, 4)), Q(1, 5))
    # C = 1 - 25*a**2/(12*s**2) = 1 - 650*a**2/12.
    c = sub(point(1), scale(mul(a, a), Q(650, 12)))
    assert -1 < c[0] <= c[1] < 1
    z_im = sqrt(sub(point(1), mul(c, c)))
    cos = scale(sub(sqrt(point(5)), point(1)), Q(1, 4))
    sin = sqrt(sub(point(1), mul(cos, cos)))
    powers = [(point(1), point(0))]
    for _ in range(4):
        powers.append(cmul(powers[-1], (cos, neg(sin))))
    for r, delta, label in [(a, -1, "light"), (b, 4, "heavy")]:
        h = (scale(mul(s, add(c, point(delta))), Q(1, 5)),
             scale(mul(s, z_im), Q(1, 5)))
        h1, h2 = (h[1], neg(h[0])), (neg(h[0]), neg(h[1]))
        bounds = []
        for x in range(5):
            p = add(cmul(h1, powers[x])[0], cmul(h2, powers[2*x % 5])[0])
            lo, _ = scale(add(r, scale(p, 2)), Q(1, 5))
            bound = (100000 * lo).__floor__()
            assert bound > 0
            bounds.append(bound)
        print(f"{label} row: lower bounds in units of 1/100000: {bounds}")


if __name__ == "__main__":
    run()
