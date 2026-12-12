"""Check a rationalized Round 7 witness using the local relative matrices."""

from fractions import Fraction
from itertools import product


RE = (186835, -64790, -137512, -42011, 163413,
      -87539, 53953, 79228, -163668, -75960,
      -39438, -83473, -8463, 187548, 132293,
      -174824, 193524, -112793, -95231, -199586,
      -170181, -37599, 88884, -61136, -302765)
IM = (123314, -86358, 80110, -116668, -174809,
      132906, -111649, 225798, -152731, 76717,
      11890, 67088, -104289, 249465, -143919,
      -55228, -25257, 406019, 147879, -202519,
      -96190, -16826, -59734, -84914, 75767)


def mul(z, w):
    a, b = z
    c, d = w
    return a*c-b*d, a*d+b*c


def run():
    z = list(zip(RE, IM))
    n2 = sum(a*a+b*b for a, b in z)
    total = 0
    for m in range(3):
        vectors = [
            [mul(z[5*((k+m) % 5)+(s+d) % 5], z[5*k+(s-d) % 5])
             for d in range(5)]
            for k, s in product(range(5), repeat=2)
        ]
        size = 0
        for d, e in product(range(5), repeat=2):
            a = sum(v[d][0]*v[e][0]+v[d][1]*v[e][1] for v in vectors)
            b = sum(v[d][1]*v[e][0]-v[d][0]*v[e][1] for v in vectors)
            target = (d == e) + (m == 0 and (d+e) % 5 == 0)
            size += (26*a-target*n2**2)**2 + (26*b)**2
        total += (1 if m == 0 else 2)*size
    v = Fraction(25*total, (26*n2**2)**2)
    upper = Fraction(1, 13) + Fraction(156, 775*4000)
    assert v < Fraction(1, 4000)
    assert upper < Fraction(49, 625)
    print(f"Squared norm of Gaussian-integer vector: {n2}")
    print(f"Exact local variance after normalization: {v}")
    print(f"V* <= V(witness) < 1/4000; 1/13 + 156/(775*4000) = {upper} < 49/625")


if __name__ == "__main__":
    run()
