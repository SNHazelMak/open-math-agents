"""Check the Alltop Wigner cubic moment and mana obstruction over Q(sqrt(5))."""

from collections import Counter
from itertools import product


def mul(x, y):
    a, b = x
    c, d = y
    return a * c + 5 * b * d, a * d + b * c


def sign(a, b):
    if a * b >= 0:
        return (a + b > 0) - (a + b < 0)
    return (1 if a > 0 else -1) * (1 if a * a > 5 * b * b else -1)


def main():
    sites = list(product(range(5), repeat=2))
    twice_sums = Counter()
    for v, w in sites:
        n = Counter((4 * (a**3 + 6 * a * b**2) + v * a + w * b) % 5
                    for a, b in sites)
        assert n[1] == n[4] and n[2] == n[3]
        twice_sums[2 * n[0] - n[1] - n[2], n[1] - n[2]] += 1
    cubes = [(mul(mul(z, z), z), count) for z, count in twice_sums.items()]
    assert tuple(sum(w[i] * count for w, count in cubes) for i in range(2)) == (20000, 0)
    l1 = tuple(sum(sign(*z) * z[i] * count for z, count in twice_sums.items()) for i in range(2))
    a, b = mul(l1, l1)
    assert sign(a - 4 * 8125, b) == 1
    print("2*S_b=(a,b) means a+b*sqrt(5); histogram:", sorted(twice_sums.items()))
    print("sum f^3 = 4; twice sum |f| =", l1, "in the basis (1, sqrt(5))")
    print("Hankel bound at Alltop: 11/200; Holder bound at Alltop: strictly below 1/13")


if __name__ == "__main__":
    main()
