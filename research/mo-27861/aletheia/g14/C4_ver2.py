"""Independent coordinate enumeration for C4. No GAP, BCM formula or Aut library."""

from itertools import product


def power(mul, x, n):
    y = (0,) * len(x)
    while n:
        if n & 1:
            y = mul(y, x)
        x = mul(x, x)
        n //= 2
    return y


def pm(m):
    n = 2**m
    q = n // 4
    one = (0, 0, 0)

    def theta(j, f):
        return ((q + 1) * j + 2 * q * f) % n, (j + f) % 2

    if m == 3:
        assert theta(*theta(1, 0)) != (1, 0)
        print("m=3: theta^2(a) != a, as expected outside the range")
        return

    def mul(x, y):
        i, e, t = x
        j, f, u = y
        if t:
            j, f = theta(j, f)
        return ((i + j) % n, e ^ f, t ^ u)

    points = list(product(range(n), range(2), range(2)))
    assert all(theta(*theta(i, e)) == (i, e) for i, e, _ in points)
    invols = [x for x in points if x != one and mul(x, x) == one]
    candidates = [x for x in points if power(mul, x, n) == one
                  and power(mul, x, n // 2) != one]
    autos = set()
    for x, y in product(candidates, invols):
        # x,y must span the Frattini quotient with coordinates i mod 2, t.
        if (x[0] * y[2] - x[2] * y[0]) % 2 == 0:
            continue
        b = mul(power(mul, x, n-q-1), mul(mul(y, x), y))
        if b == one or mul(b, b) != one or mul(x, b) != mul(b, x):
            continue
        if mul(mul(y, b), y) == mul(power(mul, x, 2*q), b):
            autos.add((x, b, y))
    expected = {((i, e, 0), (2*q*e, 1, 0), (q*k, k % 2, 1))
                for i, e, k in product(range(1, n, 2), range(2), range(4))}
    assert autos == expected and len(autos) == 4*n
    print(f"m={m}: P tested {len(candidates)*len(invols)} candidate pairs, "
          f"{len(autos)} automorphisms", end="; ")


def successor(q):
    # D8 x C_q x C_2, in coordinates r^i s^j u^k v^l.
    one = (0, 0, 0, 0)

    def mul(x, y):
        i, j, k, l = x
        a, b, c, d = y
        return ((i + (-a if j else a)) % 4, j ^ b, (k + c) % q, l ^ d)

    def spans(gens):
        # Gaussian elimination in H/Phi(H).
        basis = {}
        for g in gens:
            v = sum((e & 1) << i for i, e in enumerate(g))
            while v and v.bit_length() in basis:
                v ^= basis[v.bit_length()]
            if not v:
                return False
            basis[v.bit_length()] = v
        return True

    points = list(product(range(4), range(2), range(q), range(2)))
    r0, s0 = (1, 0, 0, 0), (0, 1, 0, 0)
    inv = [x for x in points if x != one and mul(x, x) == one]
    order4 = [x for x in points if mul(x, x) != one and power(mul, x, 4) == one]
    central = [x for x in points if all(mul(x, g) == mul(g, x) for g in (r0, s0))]
    us = [x for x in central if power(mul, x, q // 2) != one]
    vs = [x for x in inv if x in central]
    pairs = [(r, s) for r, s in product(order4, inv)
             if power(mul, mul(r, s), 2) == one]
    count = sum(spans((r, s, u, v)) for (r, s), u, v in product(pairs, us, vs))
    assert count == 1024*q
    print(f"H tested {len(pairs)*len(us)*len(vs)} tuples, {count} automorphisms")


if __name__ == "__main__":
    pm(3)
    for m in range(4, 11):
        pm(m)
        successor(2**(m-2))
