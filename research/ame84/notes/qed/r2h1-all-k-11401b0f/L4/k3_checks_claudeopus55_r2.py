"""Exact arithmetic checks for proof_claudeopus55_r2.md (L4, round 2).

Every mathematical claim in the note is proved by hand; this script only re-checks the finite
algebra exactly (sympy rationals / integer enumeration).  Sections:

  A. Fourier (Moebius) identities at multiplicity k = 3, minimum distance >= 3 (note, section 2).
  B. Parity lemma: the numerators k*F_A are odd for odd k, = 2 mod 4 for k = 2 mod 4 (section 2).
  C. Root distance distribution at k = 3 (section 2).
  D. Case table of the splice lemma (section 3) and the bound on weight-8 splice families.
  E. A numerical-free sanity test of the Moebius machinery on a random subset of Q^4 (exact
     rationals), confirming E[F_B^2] = 4^|B| #{(x,y): x_B = y_B} / |C|^2 and orthogonality.

Run: python k3_checks_claudeopus55_r2.py  (output saved next to it).
"""
import itertools, random
from fractions import Fraction as Fr
import sympy as sp

n = 8
sites = range(n)
out = []
def say(s=""):
    print(s); out.append(s)

# ---------------- A ----------------
say("A. Fourier identities, k = 3, |C| = 768, minimum distance >= 3")
triples = list(itertools.combinations(sites, 3))
P = {D: sp.Symbol("P_" + "".join(map(str, D))) for D in triples}
N = 768
def EF2(B):
    """E[F_B^2] where F_B is the projection of F = 4^8 1_C / |C| onto the sites B."""
    b = len(B)
    if b <= 4:
        return sp.Integer(1)
    if b == 5:
        comp = tuple(s for s in sites if s not in B)
        pairs = N + 2 * P[comp]          # ordered pairs agreeing on B: diagonal + 2 * (distance-3 pairs with mask B^c)
        return sp.Rational(4 ** 5, N ** 2) * pairs
    return sp.Rational(4 ** b, N)           # |B| >= 6: only the diagonal agrees (distance >= 3)
def normsq(A):
    return sp.expand(sum((-1) ** (len(A) - r) * EF2(B) for r in range(len(A) + 1) for B in itertools.combinations(A, r)))
# |A| = 5
A5 = (0, 1, 2, 3, 4)
say(f"  |A|=5, A={A5}:  ||F_A||^2 = {normsq(A5)}   (claim 1/3 + P_(567)/288)")
assert sp.simplify(normsq(A5) - (sp.Rational(1, 3) + P[(5, 6, 7)] / 288)) == 0
for J in itertools.combinations(sites, 2):
    U = tuple(s for s in sites if s not in J)
    claim = sp.Rational(7, 3) - sum(P[D] for D in triples if set(J) <= set(D)) / 288
    assert sp.simplify(normsq(U) - claim) == 0
say("  |A|=6: ||F_U||^2 = 7/3 - (sum of P_D over triples D containing J = U^c)/288   checked for all 28 U")
for i in sites:
    V = tuple(s for s in sites if s != i)
    claim = -3 + sum(P[D] for D in triples if i in D) / sp.Integer(288)
    assert sp.simplify(normsq(V) - claim) == 0
say("  |A|=7: ||F_V||^2 = -3 + (sum of P_D over triples D containing i = V^c)/288   checked for all 8 V")
claim8 = sp.Rational(73, 3) - sum(P.values()) / sp.Integer(288)
assert sp.simplify(normsq(tuple(sites)) - claim8) == 0
say("  |A|=8: ||F_[8]||^2 = 73/3 - P_3/288   checked")
# consequences of ||F_A||^2 >= 1/9
lo_site = 288 * (3 + sp.Rational(1, 9))
hi_pair = 288 * (sp.Rational(7, 3) - sp.Rational(1, 9))
hi_tot8 = 288 * (sp.Rational(73, 3) - sp.Rational(1, 9))
say(f"  per site i: sum_(D ni i) P_D >= {lo_site};  per pair J: sum_(D sup J) P_D <= {hi_pair};  P_3 <= {hi_tot8} (from |A|=8)")
say(f"  summing: 3 P_3 >= 8*{lo_site} = {8*lo_site} -> P_3 >= {sp.ceiling(8*lo_site/3)};  3 P_3 <= 28*{hi_pair} = {28*hi_pair} -> P_3 <= {sp.floor(28*hi_pair/3)}")
say("  every P_D is even (sum of overlaps 6 or 8), hence 2390 <= P_3 <= 5972")
assert sp.ceiling(8 * lo_site / 3) == 2390 and sp.floor(28 * hi_pair / 3) == 5973

# ---------------- B ----------------
say("")
say("B. Parity lemma: k F_A = sum_{B subset A} (-1)^{|A|-|B|} k F_B, with k F_B = k for |B|<=4, = 4^{|B|-4} n_B for |B|>=5")
for a in range(5, 9):
    s = sum((-1) ** (a - r) * sp.binomial(a, r) for r in range(5))   # coefficient of k from the |B|<=4 terms
    say(f"  |A|={a}: sum_(r<=4) (-1)^(|A|-r) C(|A|,r) = {s}   (= (-1)^|A| C(|A|-1,4) = {(-1)**a*sp.binomial(a-1,4)})")
    assert s == (-1) ** a * sp.binomial(a - 1, 4) and s % 2 == 1
say("  all odd -> kF_A = k*odd + (multiple of 4) pointwise: odd if k odd, 2 mod 4 if k = 2 mod 4")

# ---------------- C ----------------
say("")
say("C. Root distance distribution N_0..N_8 of a word x in C (k = 3, N_1 = N_2 = 0, N_0 = 1)")
Ns = sp.symbols("N3:9")
N3, N4, N5, N6, N7, N8 = Ns
dist = {0: 1, 1: 0, 2: 0, 3: N3, 4: N4, 5: N5, 6: N6, 7: N7, 8: N8}
eqs = []
for j in range(5):   # number of words agreeing with x on a fixed j-set, summed over all j-sets
    eqs.append(sp.Eq(sum(dist[i] * sp.binomial(n - i, j) for i in range(n + 1)), sp.binomial(n, j) * 3 * 4 ** (4 - j)))
sol = sp.solve(eqs, [N4, N5, N6, N7, N8], dict=True)[0]
for v in (N4, N5, N6, N7, N8):
    say(f"  {v} = {sol[v]}")
assert sol[N4] == 140 - 5 * N3 and sol[N5] == 56 + 10 * N3 and sol[N6] == 308 - 10 * N3
assert sol[N7] == 184 + 5 * N3 and sol[N8] == 79 - N3
say("  hence N3 <= 28 (from N4 >= 0)")
say("  Zero-pair census: for a 2-set Z, words agreeing with x exactly on Z: M6(Z) = 11 - M3(Z)")
M3, M4, M5, M6 = sp.symbols("M3:7")
dd = {0: 1, 1: 0, 2: 0, 3: M3, 4: M4, 5: M5, 6: M6}
eqs = [sp.Eq(sum(dd[i] * sp.binomial(6 - i, j) for i in range(7)), sp.binomial(6, j) * 3 * 4 ** (2 - j)) for j in range(3)]
s2 = sp.solve(eqs, [M4, M5, M6], dict=True)[0]
say(f"  M4 = {s2[M4]}, M5 = {s2[M5]}, M6 = {s2[M6]}")
assert s2[M6] == 11 - M3

# ---------------- D ----------------
say("")
say("D. Splice lemma case table: Y = supp_x(y), decompositions Y = A u A', Y = B u B' (|A|,|A'|,|B|,|B'| in {3,4})")
say("   E = (A n B) u (A' n B'), F = (A n B') u (A' n B); contradiction available iff |E| <= 4 and |F| <= 4")
for w in (6, 7, 8):
    Y = list(range(w))
    parts = set()
    for a in (3, 4):
        for A in itertools.combinations(Y, a):
            Ac = tuple(s for s in Y if s not in A)
            if len(Ac) in (3, 4):
                parts.add(frozenset([frozenset(A), frozenset(Ac)]))
    parts = list(parts)
    table = {}
    for p1, p2 in itertools.combinations(parts, 2):
        A, Ac = list(p1)
        B, Bc = list(p2)
        E = (A & B) | (Ac & Bc); F = (A & Bc) | (Ac & B)
        assert E and F
        ok = len(E) <= 4 and len(F) <= 4
        sm1, sm2 = min(p1, key=lambda s: (len(s), sorted(s))), min(p2, key=lambda s: (len(s), sorted(s)))
        t = len(sm1 & sm2)
        table.setdefault(t, set()).add(ok)
    say(f"  weight {w}: {len(parts)} decompositions; |smaller-part intersection| -> contradiction? {dict(sorted((t, sorted(v)) for t, v in table.items()))}")
    for t, v in table.items():
        assert len(v) == 1
# max family of 4|4 cuts with pairwise odd intersections
cuts = [frozenset(A) for A in itertools.combinations(range(8), 4) if 0 in A]
G = {c: [d for d in cuts if d != c and len(c & d) % 2 == 1] for c in cuts}
best = []
def bk(R, Pset, Xset):
    global best
    if not Pset and not Xset:
        if len(R) > len(best):
            best = list(R)
        return
    for v in list(Pset):
        bk(R + [v], [u for u in Pset if u in G[v]], [u for u in Xset if u in G[v]])
        Pset = [u for u in Pset if u != v]; Xset = Xset + [v]
bk([], cuts, [])
say(f"  weight 8: maximum number of cuts pairwise meeting in an odd number of sites = {len(best)}: {[sorted(c) for c in best]}")
assert len(best) == 5
assert not any(all(len(c & d) % 2 for c, d in itertools.combinations(S6, 2)) for S6 in itertools.combinations(cuts, 6))
say("  (brute force over all 6-subsets of the 35 cuts confirms that no 6 cuts qualify)")

# ---------------- E ----------------
say("")
say("E. Exact sanity test of the projection / Moebius formulas on a random subset of Q^4")
random.seed(12345)
m = 4
allw = list(itertools.product(range(4), repeat=m))
C = random.sample(allw, 37)
Cs = set(C)
def proj(B):
    """F_B(u) = 4^|B| n_B(u)/|C| as a dict on Q^B."""
    d = {}
    for u in itertools.product(range(4), repeat=len(B)):
        d[u] = Fr(4 ** len(B) * sum(1 for x in C if tuple(x[s] for s in B) == u), len(C))
    return d
projs = {B: proj(B) for r in range(m + 1) for B in itertools.combinations(range(m), r)}
def comp(A):
    """Fourier component F_A as a function on Q^m (Moebius inversion of projections)."""
    return {x: sum((-1) ** (len(A) - len(B)) * projs[B][tuple(x[s] for s in B)]
                   for r in range(len(A) + 1) for B in itertools.combinations(A, r)) for x in allw}
comps = {A: comp(A) for A in projs}
def ip(f, g):
    return sum(f[x] * g[x] for x in allw) / len(allw)
for A1 in comps:
    for A2 in comps:
        if A1 != A2:
            assert ip(comps[A1], comps[A2]) == 0
for B in projs:
    agree = sum(1 for x in C for y in C if all(x[s] == y[s] for s in B))
    lhs = sum(v * v for v in projs[B].values()) / 4 ** len(B)
    assert lhs == Fr(4 ** len(B) * agree, len(C) ** 2)
    # Moebius: E F_B^2 = sum_{A subset B} ||F_A||^2
    assert lhs == sum(ip(comps[A], comps[A]) for r in range(len(B) + 1) for A in itertools.combinations(B, r))
say("  orthogonality of all 16 components, E[F_B^2] = 4^|B| agree_B/|C|^2 and E[F_B^2] = sum_{A in B} ||F_A||^2: OK")
say("")
say("ALL CHECKS PASSED")
open(__file__.replace(".py", "_output.txt"), "w").write("\n".join(out) + "\n")
