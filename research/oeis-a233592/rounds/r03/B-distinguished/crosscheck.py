"""(1) Check the proved lower bounds for den(rho) (claims C4-C6) on every distinguished word of a box.
(2) Check family_search's enumeration: box words with b_1..b_{L-3} <= B that pass the pruning tests are exactly the
    family_search words that lie in the box; pruned words fail (ii).
usage: py -X utf8 crosscheck.py L BOX B"""
import sys
from math import gcd
from fractions import Fraction as F
from explore import dist_words, x1_of
from verify_unit import conts
import family_search as fs

L = int(sys.argv[1]); BOX = int(sys.argv[2]); B = int(sys.argv[3])
st, hits = fs.search(L, B)
fam = set((w, q) for w, q in fs.WORDS if max(w[:-1]) <= BOX)
print('family_search', st)
n = 0; passing = set(); hitsbox = 0; tot = 0
for w, q in dist_words(L, BOX):
    tot += 1
    pre = w[:-1]; b1 = w[0]
    al, ga = conts(pre)
    A, g, a1, g1 = al[L], ga[L], al[L-1], ga[L-1]
    p = 1
    for x in pre[:-1]: p *= x
    X, Y = x1_of(w, q)
    rho = 1 + 1/X
    den = rho.denominator
    if L % 2 == 0:
        Psi = a1*g + 2*p
        assert rho == F(a1*Psi, g*g1*g1)
        assert den * gcd(g, 2*p*a1) >= g                             # (E1')
        assert den * gcd(g1, a1)**2 * gcd(g1, p)**2 >= g1*g1        # (E2)
        assert (p // pre[-2]) % gcd(g1, a1) == 0 and p % gcd(g, g1) == 0 and p % gcd(A, a1) == 0 and p % gcd(A, g) == 0
    else:
        Phi = A*g1 + 2*p
        assert Phi == a1*g + p
        assert rho == F(A*a1*a1, g1*Phi)
        assert (gcd(A, 2*p) * gcd(a1, p)**2) % gcd(Phi, A*a1*a1) == 0
        assert den * gcd(Phi, A*a1*a1) >= Phi                       # (O1)
    m0 = fs.min_m(den) if den <= b1*b1 else b1 + 1
    if m0 <= b1: hitsbox += 1; print('BOX HIT', w, q)
    if max(w[:L-3]) > B: continue
    n += 1
    ga_ = gcd(a1, p); bL1 = pre[-1]; bL2 = pre[-2]; pre3 = list(w[:L-3])
    P3 = 1
    for x in pre3: P3 *= x
    bL3 = pre3[-1]
    if L % 2 == 0:
        keep = (bL2*ga[L-2] < b1*P3*P3*bL3*ga[L-3]) and (g1 <= b1*gcd(g1, a1)*gcd(g1, p)) and (bL1*g1 < 2*p*a1*b1*b1)
    else:
        K = bL3*al[L-3]*P3
        keep = (bL2*bL2*al[L-2]*ga[L-2] < 2*P3*K*K*b1*b1) and (bL1*a1*g1 < 2*p*ga_*ga_*b1*b1)
    if keep: passing.add((tuple(w), q))
    else: assert m0 > b1
print('box words', tot, 'with prefix<=B', n, 'passing pruning', len(passing), 'family words in box', len(fam),
      'equal', passing == fam, 'box (ii)-hits', hitsbox)

