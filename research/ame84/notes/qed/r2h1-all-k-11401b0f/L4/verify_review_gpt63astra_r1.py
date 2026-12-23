"""Verifier checks (computer-assisted exact, finite arithmetic only) for L4/proof_gpt63astra_r1.md."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb
import sympy as sp

def minpairs(n, bins):
    best = None
    for c in product(range(n+1), repeat=bins):
        if sum(c) == n:
            v = sum(comb(x, 2) for x in c)
            best = v if best is None else min(best, v)
    return best

print("S1 min equal pairs, 10 letters in 3 bins:", minpairs(10, 3))
print("S1 pairs at (3,3,2):", 2*comb(3,2)+comb(2,2))
print("S1 triples containing i:", comb(7,2), "five-sets containing i:", comb(7,4))
print("S1 intersection total >=", comb(7,2)*12, " union total =", comb(7,4)*7)
print("S1 fibre size: 3 fixed sites -> k*4 =", 3*4, "; x + 10 partners + last =", 1+10+1)
print("S3 masks containing i:", comb(7,3), "triples in mask containing i:", comb(3,2), "five-sets containing mask:", 4)
print("S3 252-3c <= 245-4c solvable for c>=0:", any(252-3*c <= 245-4*c for c in range(0, 36)))

# S2 inequalities
print("S2 min |I| with 9 <= 4+2|I|:", min(I for I in range(5) if 9 <= 4+2*I))
print("S2 min h with 4h+(4-h) >= 12:", min(h for h in range(5) if 4*h+(4-h) >= 12))

# S3: triangle-free graphs with min degree >= 2 on n <= 4 vertices
for n in range(1, 6):
    E = list(combinations(range(n), 2))
    found = []
    for mask in range(1 << len(E)):
        es = [E[t] for t in range(len(E)) if mask >> t & 1]
        deg = [0]*n
        for a, b in es: deg[a] += 1; deg[b] += 1
        if min(deg) < 2: continue
        s = set(es)
        if any((a,b) in s and (a,c) in s and (b,c) in s for a,b,c in combinations(range(n),3)): continue
        found.append(es)
    print(f"S3 n={n}: triangle-free min-deg>=2 graphs:", len(found), (found[:3] if n == 4 else ""))

# S3 list bounds: 5 entries into m contexts each used <=2 times -> min number used twice
for m in (3, 4):
    best = min(sum(1 for x in c if x == 2) for c in product(range(3), repeat=m) if sum(c) == 5)
    print(f"S3 5 entries in {m} contexts (<=2 each): min doubles =", best)

# S4 algebra
b, beta, Eb2 = sp.symbols("b beta Ebb")
ET = 6*sp.Rational(3,4)
ET2 = sp.Rational(3,4)*beta + ET + 30*sp.Rational(9,16)
Ef = sp.simplify(ET2 - 9*ET + 20)
print("S4 E f(T) =", Ef)
print("S4 f(6+b) - (2+4b+b(b-1)) =", sp.expand((6+b-4)*(6+b-5) - (2+4*b+b*(b-1))))
ERc = sp.simplify(Ef - sp.Rational(3,16)*(2 + 4*beta + Eb2))
print("S4 E[1_Rc f(T)] =", ERc)
print("S4 sum E n(n-1) check: 4*(3/16)*(6+beta) - 6*(3/4) =", sp.simplify(4*sp.Rational(3,16)*(6+beta) - 6*sp.Rational(3,4)))
P2, P3 = sp.symbols("P2 P3")
P1 = sp.Rational(3,4) - 2*P2 - 3*P3
P0 = 1 - P1 - P2 - P3
print("S4 P0 - P3 - (1/4+P2+P3) =", sp.simplify(P0 - P3 - (sp.Rational(1,4)+P2+P3)))
sol = sp.solve(sp.Eq(sp.Rational(1,2) - sp.Rational(3,16)*Eb2, sp.Rational(3,16) + beta/64), Eb2)[0]
print("S4 E b(b-1) upper bound =", sol)
bmax = sp.solve(sp.Eq(2*beta - 2, sol), beta)[0]
print("S4 beta bound =", bmax, "; 384*beta =", 384*bmax, "=", float(384*bmax))
print("S4 total pairs bound floor(28*674/3) =", (28*674)//3)

# S4 pointwise inequality h(4-T) <= 2 f(T) + #{n_i=3} for all n in {0..3}^6
bad = 0
for n in product(range(4), repeat=6):
    T = sum(n); h = n.count(0); f = (T-4)*(T-5)
    if h*(4-T) > 2*f + n.count(3): bad += 1
print("S4 pointwise inequality violations over {0..3}^6:", bad)

# S1/S3 lower vs upper: 1536 pairs
print("S3 pairs lower bound 768*4/2 =", 768*4//2)
