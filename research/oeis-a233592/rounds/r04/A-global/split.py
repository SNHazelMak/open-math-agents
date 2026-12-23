from collections import Counter
from fractions import Fraction as F
from math import gcd, isqrt
from pathlib import Path
import json

counts = Counter()


def check(k, A, B, C, D, P, Z, m, source):
    d = P//gcd(P, m)
    J = m*P//gcd(m*P, B*D*Z)
    h, g = gcd(A, C), gcd(B, D)
    G = gcd(C//h, D//g)
    H = gcd(A//h, B//g)
    W = G*H//gcd(H, k)
    assert gcd(d, W)*gcd(d, J) == d
    assert gcd(d, W) == gcd(d, (D//g)*((B//g)//gcd(B//g, k)))
    counts[source, 'checked'] += 1
    if d > 1:
        counts[source, 'nonintegral'] += 1
        if gcd(d, W) == d:
            counts[source, 'row only'] += 1
        elif gcd(d, W) == 1:
            counts[source, 'denominator only'] += 1
        else:
            counts[source, 'mixed'] += 1


def run(k, a, digits=None):
    A, B, C, D, P = a, a, 1, 0, a
    for i in range(1, 24 if digits is None else len(digits)+1):
        Z, m = abs(A*A-k*C*C), abs(A*B-k*C*D)
        b = (m+isqrt(k*P*P))//Z
        if digits is not None:
            assert b == digits[i-1]
        if i >= 2 and (digits is None or i == len(digits)):
            check(k, A, B, C, D, P, Z, m, 'real' if digits is None else 'scaled')
        A, B, C, D, P = b*A+B, b*A, b*C+D, b*C, b*P


for k in range(2, 10001):
    a = isqrt(k)
    if a*a != k:
        run(k, a)
path = Path(__file__).resolve().parents[2] / 'r01' / 'D-compute' / 'mining.json'
for record in json.loads(path.read_text(encoding='utf-8'))['mining']['records']:
    a = record['a_min']
    k = a*a*(1+1/F(record['X']))
    assert k.denominator == 1
    run(k.numerator, a, record['digits'])
for key, count in sorted(counts.items()):
    print(key, count)
