"""Exact supplemental checks for the draft-2 review (standard library only)."""

from fractions import Fraction
from itertools import product

points = tuple(product(range(5), repeat=2))
origin = (0, 0)


def add(x, y):
    return tuple((a + b) % 5 for a, b in zip(x, y))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y)) % 5


def cubic_trace(x):
    a, b = x
    return (2 * (a**3 + 6 * a * b**2)) % 5


def equal_in_zeta5(a, b):
    # The sole relation among 1, zeta, ..., zeta^4 is their sum.
    return len({x - y for x, y in zip(a, b)}) == 1


targets = [(0,) * 5] + [
    tuple(5 * sign if i == k else 0 for i in range(5))
    for sign in (-1, 1)
    for k in range(5)
]
counts = [0] * len(targets)
for u, v in product(points, repeat=2):
    if u == v == origin:
        continue
    terms = [0] * 5
    for x in points:
        exponent = (cubic_trace(x) - cubic_trace(add(x, u)) + dot(v, x)) % 5
        terms[exponent] += 1
    matches = [i for i, target in enumerate(targets) if equal_in_zeta5(terms, target)]
    assert len(matches) == 1 and (matches[0] == 0) == (u == origin)
    counts[matches[0]] += 1
assert counts[0] == 24 and sum(counts[1:]) == 600
print(f"Alltop off-origin overlaps: {counts[0]} zero, {sum(counts[1:])} exactly +/-zeta^k/5")

# For delta_0, the translation joint eigenbasis consists of normalized
# characters, each having squared amplitude 1/25 at 0.
prob_translation = [Fraction(1, 25)] * 25
prob_modulation = [Fraction(1)] + [Fraction(0)] * 24
collision = lambda probabilities: sum(p * p for p in probabilities)
assert collision(prob_translation) == Fraction(1, 25)
assert collision(prob_modulation) == 1
print("delta_0: translation collision = 1/25; modulation collision = B(0,0) = 1")

assert Fraction(10247074223356294, 10**17) < Fraction(1025, 10000)
print("Reported exploratory minimum 0.10247074223356294 rounds to 0.1025 but is below it")
