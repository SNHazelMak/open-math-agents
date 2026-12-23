"""Independent forward check using unnormalized integer defining polynomials."""
from collections import Counter
import json
from math import isqrt
from pathlib import Path
from time import perf_counter


def first_hit(k, states):
    # A*x^2-B*x-C=0, discriminant = R^2*k. Precompute a certified lower
    # bound to approximate the digit, then certify by polynomial signs.
    A, B, C, R = 1, 0, k, 2
    lower = isqrt(k << 384)
    for i in range(states):
        d = (B + ((R * lower) >> 192)) // (2 * A)
        if (A * (d + 1) - B) * (d + 1) <= C:
            d = (B + isqrt(B*B + 4*A*C)) // (2*A)
        assert d >= 1 and (A*d - B)*d < C < (A*(d+1) - B)*(d+1)
        if A*d == B == C:
            return i
        Ad = A*d
        A, B, C, R = C + (B-Ad)*d, (2*Ad-B)*d, Ad*d, R*d
    return None


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    start = perf_counter()
    hits = {}
    checked = 0
    for k in range(2, 100001):
        a = isqrt(k)
        if a*a == k:
            continue
        checked += 1
        first = first_hit(k, 60)
        if first is not None:
            hits[k] = first
        assert (first == 2) == (2*a*a % (k-a*a) == 0)
    print(checked, Counter(hits.values()), checked-len(hits), perf_counter()-start)
    (here / "independent-hits.json").write_text(json.dumps(hits), encoding="utf8")
