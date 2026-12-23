"""Additional direct checks of the corpus and saved traces; run without -O."""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt
import json
from pathlib import Path

here = Path(__file__).resolve().parent


def surd_orbit(k, steps):
    # x=(A+B sqrt(k))/C.  Every digit uses a single integer square root.
    A, B, C = 0, 1, 1
    seq, first = [], None
    for i in range(steps):
        b = (A + isqrt(B*B*k)) // C
        assert b > 0 and B > 0 and C > 0
        seq.append(b)
        r = b*C - A
        new = b*C*r, b*C*B, B*B*k - r*r
        if first is None and new[0]*C == A*new[2] and new[1]*C == B*new[2]:
            first = i
        t = gcd(*new)
        A, B, C = (v//t for v in new)
    return seq, first


def check_record(r):
    q, word = r["q"], r["digits"]
    X, Y = Fraction(r["X"]), Fraction(r["Y"])
    U = q*(q+4)
    assert Y > 0 and X*(X+1) == U*Y*Y
    # Verify digits and terminal state in the forward direction.
    for b in word:
        assert X >= b or (b-X)**2 < U*Y**2
        assert X < b+1 and U*Y**2 < (b+1-X)**2
        den = U*Y**2 - (b-X)**2
        X, Y = b*(b-X)/den, b*Y/den
    assert 2*X == q and 2*Y == 1


if __name__ == "__main__":
    records = json.loads((here.parent / "mining.json").read_text())["mining"]["records"]
    assert records == json.loads((here / "mining-check.json").read_text())["mining"]["records"]
    saved = json.loads((here.parent / "results.json").read_text())
    old = saved["mining"]["records"]
    lookup = {(r["q"],tuple(r["digits"])):r for r in records}
    for r in old:
        assert all(lookup[r["q"],tuple(r["digits"])][key] == val
                   for key,val in r.items() if key != "pattern")
    for r in records:
        check_record(r)
    print("first digit:", Counter(r["digits"][0] for r in records))
    print("first digit above 1e9:", Counter(r["digits"][0] for r in records if r["q"] > 10**9))
    print("max q with first digit >1:", max(r["q"] for r in records if r["digits"][0] > 1))
    # If the first digit in the word is <=5, a<=5, hence k<=35.
    hits = Counter()
    for k in range(2, 36):
        if isqrt(k)**2 != k:
            digits, hit = surd_orbit(k, 10)
            hits[hit] += 1
            assert hit in (2, None)
    print("first hit 0..9 for 2<=k<=35:", hits)
    examples = saved["forward"]["late_or_missing_examples"]
    for row in examples:
        digits, hit = surd_orbit(row["k"], 60)
        assert hit is None and row["digits"] == digits[:10] + ["..."] + digits[-5:]
    print("saved traces verified:", len(examples))
    direct = json.loads((here / "independent-hits.json").read_text())
    rerun = json.loads((here / "forward-hits.json").read_text())
    assert direct == rerun
    assert {str(i):n for i,n in Counter(direct.values()).items()} == saved["forward"]["fixed_onset_counts"]
    print("identical first-hit maps:", len(direct))
