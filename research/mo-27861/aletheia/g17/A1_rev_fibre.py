"""Repair checks for the corrected fibre product and the finite centre range.

Does not start GAP. Reads saved P4/P5 transcripts only.
"""
import ast
import re
from collections import Counter
from math import gcd, prod
from pathlib import Path

base = Path(__file__).resolve().parent.parent


def hom(a, b):
    return prod(gcd(x, y) for x in a for y in b)


def main():
    p4 = "\n".join(p.read_text(encoding="utf-8", errors="replace")
                   for p in sorted((base / "g15").glob("P4_check_small.out")))
    filtered = {}
    m3 = []
    for line in re.findall(r"^SURVIVOR (.*)$", p4, re.M):
        n, i, z, good, q, v, t0, w, zi, mul = ast.literal_eval(line)
        if n == 8:
            m3.append((i, z, w, v, t0))
        if (len(z) == 1 and max(w) < 4) or (n <= 16 and n * prod(z) != 512):
            continue
        if hom(w, z) < prod(z) * prod(zi):
            filtered[(n, i, tuple(z))] = (list(w), v, t0)
    assert m3 == [(3, [64], [2, 2], 2, 7)]
    assert len(filtered) == 21
    # Finite centre search: m+n >= 9 and 2 <= n <= 6, no source-order cutoff.
    for (n, i, z), (w, v, t0) in filtered.items():
        nn = (prod(z)).bit_length() - 1
        assert 2 <= nn <= 6 and max(z) >= 4 and len(w) >= 2
        assert n * prod(z) >= 512
        # Raised largest factor contributes |Z|; the other factors contribute >= 2.
        largest = max(w)
        others = [x for x in w]
        others.remove(largest)
        assert hom([max(z)], z) == prod(z)
        assert hom(others, z) >= 2
        assert t0 >= nn + 1 and v >= 2 and v + t0 <= 9
        assert v + t0 >= 2 + nn + 1
    census = "\n".join(p.read_text(encoding="utf-8", errors="replace")
                       for p in sorted((base / "g16").glob("P5_check_?.out")))
    pairs = {}
    for a, spec in re.findall(r"^BEGIN (\d+) (.*)$", census, re.M):
        n, i, z = ast.literal_eval(spec)
        pairs[int(a)] = (n, i, tuple(z))
    assert set(pairs) == set(range(1, 22))
    assert set(pairs.values()) == set(filtered)
    bases = {}
    for a, ns, z in re.findall(r"^BASE (\d+) \[K then W\] (\[.*?\]) Z (\[.*?\])", census, re.M):
        bases[int(a)] = ast.literal_eval(ns), ast.literal_eval(z)
    assert set(bases) == set(pairs)
    for a, (ns, z) in bases.items():
        w = filtered[pairs[a]][0]
        assert Counter(ns[-len(w):]) == Counter(w)
        korders = ns[:-len(w)]
        assert korders and max(korders).bit_length() <= max(z).bit_length()
        assert max(z) % max(korders) == 0
        e = max(z)
        # Printed A1_gen factors used the logarithm. They differ for every pair.
        assert all(e * d != (e.bit_length() - 1) * d for d in w)
    # Third equality case: wrong factors cannot realize P^ab = C2 x C64.
    ns, z = bases[3]
    w = ns[-2:]
    assert pairs[3] == (16, 3, (32,)) and w == [2, 4] and z == [32]
    elog = 5
    wrong = [elog * d for d in w]
    assert wrong == [10, 20]
    # Kernel of C_10 x C_20 -> C2 x C4 is C5^2, so the 2-primary part is W.
    assert [x // gcd(x, d) for x, d in zip(wrong, w)] == [5, 5]
    assert max(wrong) // 5 <= 4
    # Stem cover has abelianization W, and Z has exponent 32, so every
    # quotient of that wrong fibre product times Z has 2-exponent at most 32.
    assert max(w) <= 32 and z == [32]
    correct = [32 * d for d in w]
    assert correct == [64, 128]
    assert max(correct) >= 64
    print("m=3 tentative pair removed by F1:", m3)
    print("21 centres in 4..64, exponent >= 4, n<=6")
    print("exp K divides exp Z on all 21 BASE rows")
    print("wrong factors", wrong, "cannot give 2-exponent 64; corrected", correct)
    print("A1 REV FIBRE PASS")


if __name__ == "__main__":
    main()
