# U1 verifier: brute-force the combinatorial counts of section 8 from the local implications.
import itertools, sys
from fractions import Fraction

ok = True
# (i) sum r >= 5n/2 using: 1<=c<r; r_i=2 -> (c_{i+1}>=3) or (c_{i+2}>=2)
for n in range(2, 9):
    best = None
    states = [(r, c) for r in range(2, 5) for c in range(1, r)]
    for seq in itertools.product(states, repeat=n):
        good = True
        for i in range(n):
            if seq[i][0] == 2:
                if not (seq[(i+1) % n][1] >= 3 or seq[(i+2) % n][1] >= 2):
                    good = False; break
        if not good: continue
        s = sum(r for r, c in seq)
        if best is None or s < best: best = s
    print("5n/2 n=%d min=%s bound=%s" % (n, best, Fraction(5*n, 2)))
    if best < Fraction(5*n, 2): ok = False
# (ii) m=2: r_i=2 -> r_{i+2}>=3; r_i=r_{i+3}=r_{i+4}=2 -> r_{i+2}>=4; claim sum >= 13n/5
for n in range(2, 13):
    best = None
    for seq in itertools.product([2, 3, 4], repeat=n):
        good = True
        for i in range(n):
            if seq[i] == 2 and seq[(i+2) % n] < 3: good = False; break
            if seq[i] == 2 and seq[(i+3) % n] == 2 and seq[(i+4) % n] == 2 and seq[(i+2) % n] < 4: good = False; break
        if not good: continue
        s = sum(seq)
        if best is None or s < best: best = s
    print("13n/5 n=%d min=%s bound=%s" % (n, best, Fraction(13*n, 5)))
    if best < Fraction(13*n, 5): ok = False
print("COUNT PASS" if ok else "COUNT FAIL")
