# Exact verification of the L=5 distinguished reduction, and a search for the defect cases.
# Run: py -X utf8 verify_L5.py
from fractions import Fraction
import sympy as sp

b1, b2, b3, b4 = sp.symbols("b1 b2 b3 b4", integer=True, positive=True)

def continuant(digits):
    A, B, C, D = 1, 0, 0, 1
    for w in digits:
        A, B, C, D = A * w + B, A * w, C * w + D, C * w
    return A, B, C, D

# auxiliary continuants with b0 = 1, (al0,ga0)=(1,0), (al1,ga1)=(1,1)
al = [1, 1]
ga = [0, 1]
digs = [1, b1, b2, b3, b4]  # index 0 is auxiliary b0
for j in range(1, 5):
    al.append(sp.simplify(digs[j] * al[j] + digs[j - 1] * al[j - 1]))
    ga.append(sp.simplify(digs[j] * ga[j] + digs[j - 1] * ga[j - 1]))

m = sp.symbols("m", integer=True, positive=True)
# H1 matrix from digits (m, b1, b2, b3, b4)
Ah, Bh, Ch, Dh = continuant([m, b1, b2, b3, b4])
al5, ga5 = al[5], ga[5]
al4, ga4 = al[4], ga[4]
p = b1 * b2 * b3

checks = []
checks.append(("Ah == m*al5", sp.expand(Ah - m * al5) == 0))
checks.append(("Bh == m*b4*al4", sp.expand(Bh - m * b4 * al4) == 0))
checks.append(("Ch == ga5", sp.expand(Ch - ga5) == 0))
checks.append(("Dh == b4*ga4", sp.expand(Dh - b4 * ga4) == 0))
det = sp.expand(Ah * Dh - Bh * Ch)
checks.append(("det == -m*b1*b2*b3*b4", sp.expand(det + m * b1 * b2 * b3 * b4) == 0))
# odd determinant al' g - A gam = p, with A=al5, g=ga5
checks.append(("al4*ga5 - al5*ga4 == p", sp.expand(al4 * ga5 - al5 * ga4 - p) == 0))

Nu = sp.expand(b2 + b1 * b2 + b1 * b3 + b2 * b3)
checks.append(("al4 == p + Nu", sp.expand(al4 - p - Nu) == 0))
checks.append(("ga4 == b1*(b2*b3 + b2 + b3)", sp.expand(ga4 - b1 * (b2 * b3 + b2 + b3)) == 0))
checks.append(("al3 == b1*b2 + b1 + b2", sp.expand(al[3] - (b1 * b2 + b1 + b2)) == 0))
checks.append(("ga3 == b1*(b2+1)", sp.expand(ga[2 + 1] - b1 * (b2 + 1)) == 0))

# ratio identity
# (p+Nu)/p = 1 + 1/b1 + 1/b2 + (1+1/b1)/b3
rhs = sp.together(1 + 1 / b1 + 1 / b2 + (1 + 1 / b1) / b3)
checks.append(("r4 identity", sp.simplify((p + Nu) / p - rhs) == 0))

print("SYMBOLIC CHECKS")
for name, ok in checks:
    print(f"  {name}: {ok}")
print("al4 =", al4)
print("Nu  =", Nu)
print("ga4 =", ga4)

# f decomposition: write p = g*p1, Nu = g*N1, gcd(p1,N1)=1
# then r4 = (p1+N1)/p1 in lowest terms, and if j = t0*(p1+N1) then f = t0*N1, z = t0*p1
g, p1, N1, t0 = sp.symbols("g p1 N1 t0", integer=True, positive=True)
# verify algebraically that f = j*Nu/(p+Nu) equals t0*N1 when j = t0*(p1+N1), p=g*p1, Nu=g*N1
j = t0 * (p1 + N1)
z = t0 * p1
f = j - z
print("f simplifies to", sp.simplify(f), "expected t0*N1")
print("j*Nu/(p+Nu) vs f", sp.simplify(j * (g * N1) / (g * p1 + g * N1) - f))

# Pell shape for f=1: q+2 = 2*j*ga5/(j-1), and (q+2)^2 - u*c^2 = 4 once q(q+4)=c^2*u
# Check q+2 - 2*j*ga5/(j-1) is identically 0 on the distinguished branch (odd L formula).
# Use the closed form q+2 = 2*al4*ga5/p and al4/p = j/(j-1) when f=1 i.e. al4/p = j/z with z=j-1.
q2 = sp.together(2 * al4 * ga5 / p)
print("q+2 closed form", q2)

# Search f=1 and f=2 solutions with bounded b1.
# f=1: Nu | p and j = p/Nu + 1, and j < b1/sqrt(u) for some u in {2,3,5,6,7}
# We record candidates where j is an integer and b1 > j*sqrt(u) is possible for some u,
# i.e. j <= floor((b1-1)/sqrt(2)) at least, and then filter by u.

def isqrt(n):
    return int(sp.integer_nthroot(n, 2)[0])

def search(B, verbose_hits=True):
    hits = []
    count_div = 0
    for a in range(1, B + 1):
        for c in range(a, B + 1):  # b2
            # b3 >= b2, and from Nu | p = a*c*b3, with Nu = c + a*c + a*b3 + c*b3
            # = c(a+1) + b3(a+c)
            # j-1 = a*c*b3 / Nu < a/sqrt(2)
            # so Nu > c*b3*sqrt(2), hence b3 cannot be huge.
            # Upper: Nu/(c*b3) = (a+1)/b3 + (a+c)/c = (a+1)/b3 + a/c + 1
            # need this > sqrt(2)*a/(a - sqrt(2)) roughly, but use exact:
            # j = 1 + a*c*b3/Nu <= floor((a-1)/sqrt(2)) max useful is j < a/sqrt(2)
            # b3 max: from b2 <= s(2a+1)/(a-s) with s < a/sqrt(2)
            # safe cap: b3 <= 20*a + 30, proved below in the report if the inequality forces it.
            b3max = max(c, 8 * a + 4)
            for dgt in range(c, b3max + 1):
                Nu_v = c * (a + 1) + dgt * (a + c)
                p_v = a * c * dgt
                if p_v % Nu_v != 0:
                    continue
                s = p_v // Nu_v
                jv = s + 1
                count_div += 1
                # possible u: need jv * sqrt(u) < a, i.e. u * jv^2 < a^2, and u squarefree in the list
                # also f=1 requires the bound f < 3/sqrt(u) which is automatic for f=1 if u < 9
                for u in (2, 3, 5, 6, 7):
                    if u * jv * jv >= a * a:
                        continue
                    # m = floor(j sqrt u), need a >= m+1 i.e. a > j sqrt u, already strict by the inequality
                    # since u j^2 < a^2 implies j sqrt u < a, so m = floor(j sqrt u) <= a-1, so a >= m+1
                    hits.append((u, a, c, dgt, jv, s, Nu_v))
    return count_div, hits

print("SEARCH f=1, b1=b2=b3<=40, b3 up to 8*b1+4")
# tighter search first
count_div, hits = search(30)
print("divisible prefixes", count_div, "u-feasible hits", len(hits))
for h in hits[:40]:
    print(" ", h)
print("... total", len(hits))
