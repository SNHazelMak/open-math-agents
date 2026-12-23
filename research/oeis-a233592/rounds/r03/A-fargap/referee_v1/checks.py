"""Referee symbolic / exact checks for C1, C8, C9, C10 and the C3 endpoint remark."""
from fractions import Fraction as F
import sympy as sp
import sys, os

q, B = sp.symbols('q B', positive=True)

print('--- C9 polynomial bounds')
rows = [(sp.Rational(10, 3), sp.Rational(169, 50), sp.Rational(137, 50), 5),
        (sp.Rational(7, 2), sp.Rational(169, 50), sp.Rational(29, 10), 5),
        (sp.Rational(5, 2), sp.Rational(13, 4), sp.Rational(47, 25), 4),
        (sp.Rational(7, 2), sp.Integer(4), sp.Rational(299, 100), 6)]
for R, L, d, k0 in rows:
    P = d*q**2*(B+1) + 2*(q+R)*B*(B+1) - R*q*B*(q+2-d)
    Pk = sp.expand(P.subs(B, k0))
    Pt = sp.expand(P.subs(B, q/L-2))
    b1 = sp.expand(-sp.Rational(7, 100)*q**2 + 105*q + 294 - Pk)
    b2 = sp.expand(-q**3/2200 + 4*q**2 + 14 - Pt)
    # check differences >= 0 for q >= 10000: inspect polynomial and its real roots
    def nonneg_beyond(p, Q0=10000):
        p = sp.Poly(p, q)
        roots = [r for r in sp.real_roots(p) if r >= Q0]
        return (len(roots) == 0 and p.eval(Q0) >= 0) if p.degree() > 0 else p.eval(0) >= 0
    print('row R=%s L=%s d=%s k0=%s' % (R, L, d, k0))
    print('  P(k0) =', Pk, '| bound ok:', nonneg_beyond(b1))
    print('  P(q/L-2) cubic coeff', sp.Poly(Pt, q).coeff_monomial(q**3), 'quad', sp.Poly(Pt, q).coeff_monomial(q**2),
          'lin', sp.Poly(Pt, q).coeff_monomial(q), 'const', sp.Poly(Pt, q).coeff_monomial(1), '| bound ok:', nonneg_beyond(b2))
    print('  convex in B (coef of B^2):', sp.Poly(sp.expand(P), B).coeff_monomial(B**2))
    # integer-v subcase, B in 3..5
    vmax = 2 if R != sp.Rational(5, 2) else 1
    for b in (3, 4, 5):
        Pv = sp.expand(P.subs({B: b}).subs(d, vmax)) if False else sp.expand((vmax*q**2*(b+1) + 2*(q+R)*b*(b+1) - R*q*b*(q+2-vmax)))
        ok = sp.Poly(sp.expand(-2*q**2 + 60*q + 210 - Pv), q)
        print('   v=%d B=%d: P=%s ; <= -2q^2+60q+210 for q>=10000: %s' % (vmax, b, Pv, nonneg_beyond(ok.as_expr())))
# k list in C9
ks = sorted({j*j*u for j in range(2, 6) for u in range(2, 36) if sp.factorint(u) and all(e == 1 for e in sp.factorint(u).values()) and j*j*u < 36})
print('nonsquare j^2u<36, j>1:', ks)
for k in ks:
    m = sp.integer_nthroot(k, 2)[0]; g = k - m*m
    print('  k=%d m=%d g=%d g|2m^2:%s x1=%s' % (k, m, g, (2*m*m) % g == 0, sp.N(m/(sp.sqrt(k)-m), 6)))

print('--- C8 / C10 inequalities')
eps_lo = 1/(q+2)
def check(expr, Q0, label):
    num, den = sp.fraction(sp.together(expr))
    pn, pd = sp.Poly(sp.expand(num), q), sp.Poly(sp.expand(den), q)
    rn = [r for r in sp.real_roots(pn) if r >= Q0] if pn.degree() > 0 else []
    rd = [r for r in sp.real_roots(pd) if r >= Q0] if pd.degree() > 0 else []
    val = expr.subs(q, Q0)
    print('  %-55s positive for q>=%d: %s' % (label, Q0, (not rn) and (not rd) and val > 0))
# C8 denominators
d22 = 2 + (q-3)*eps_lo/2; d23 = 3 + (q-4)*eps_lo/2; d33 = 3 + (q-5)*eps_lo/3
check(d22 - (sp.Rational(5, 2) - 5/(2*(q+2))), 5, 'd22 identity (should be 0 -> prints False)')
print('  d22 - stated:', sp.simplify(d22 - (sp.Rational(5, 2) - 5/(2*(q+2)))),
      ' d23 - stated:', sp.simplify(d23 - (sp.Rational(7, 2) - 3/(q+2))),
      ' d33 - stated:', sp.simplify(d33 - (sp.Rational(10, 3) - 7/(3*(q+2)))))
check(2*q/5 - (q-1)/d22, 12, 'C8 (2,2): 2q/5 - t/den')
check(2*q/7 - (q-1)/d23, 12, 'C8 (2,3): 2q/7 - t/den')
check(3*q/10 - (q-2)/d33, 12, 'C8 (3,3): 3q/10 - t/den')
check(sp.Rational(11, 10) - sp.Rational(4, 5)/20 - 1, 20, 'C8 D>H-1 at H=2 (eps<1/20)')
check(sp.Rational(12, 5) - sp.Rational(4, 5)/20 - sp.Rational(1, 3) - 2, 20, 'C8 D>H-1 at H=3 (eps<1/20)')
check(sp.Rational(12, 5) - sp.Rational(4, 5)/13 - sp.Rational(1, 3) - 2, 12, 'C10 D>H-1 at H=3 (eps<1/13)')
# C10
check((2*q-3)/7 - ((q-3)/(4-1/q) + sp.Rational(1, 5)), 12, 'C10 H>=4: (2q-3)/7 - ((q-3)/(4-1/q)+1/5)')
check(q/4 - sp.Rational(3, 10) - ((q-3)/(4-1/q) + sp.Rational(1, 5)), 12, 'C10 H>=4 middle step')
check((2*q-3)/7 - ((q-1)/d23 - sp.Rational(2, 5)), 12, 'C10 H=2 even: (2q-3)/7 - (t/den - 2/5)')
check((2*q-3)/7 - ((q-2)/4 - sp.Rational(2, 5)), 12, 'C10 H=3,D>=4')
check((3*q-4)/10 - ((q-2)/d33 - sp.Rational(2, 5)), 12, 'C10 H=D=3')
check((2*q-2)/5 - ((q-1)/d22 - sp.Rational(2, 5)), 12, 'C10 odd H=2')
check((3*q-4)/10 - (2*q-3)/7, 12, '(2q-3)/7 < (3q-4)/10')
print('  (q+2)*3/10-1 =', sp.simplify((q+2)*sp.Rational(3, 10) - 1), ' (q+2)*2/7-1 =', sp.simplify((q+2)*sp.Rational(2, 7) - 1))
for qq in (20, 22, 24, 26):
    print('  C8 small even q=%d: ceil(q/4)=%d < 2q/7=%s : %s' % (qq, -(-qq//4), F(2*qq, 7), -(-qq//4) < F(2*qq, 7)))

print('--- C1 identities on real orbits (exact in Q(sqrt k))')
def orbit_check(k, steps=8):
    s = sp.sqrt(k)
    x = s; xs = [x]; bs = []
    for i in range(steps):
        b = sp.floor(x); bs.append(int(b))
        x = sp.expand(sp.radsimp(b/(x-b)))
        xs.append(x)
    conj = lambda e: sp.radsimp(e.subs(s, -s)) if True else None
    ys = [sp.radsimp(-xi.subs(sp.sqrt(k), -sp.sqrt(k))) for xi in xs]
    Z = [None] + [sp.radsimp(y/(1-y)) for y in ys[1:]]
    ok = True
    for i in range(3, steps):
        ok &= sp.simplify(Z[i-1] - bs[i-1]/(Z[i]-bs[i-1])) == 0
    ok &= sp.simplify(Z[2] - (2*bs[1] + 1 - 1/(xs[2]+1))) == 0
    ok &= sp.simplify(ys[1] - xs[1]/(2*xs[1]+1)) == 0
    return ok, bs
for k in (7, 13, 14, 19, 28, 43, 61, 94, 115):
    print('  k=%d' % k, orbit_check(k))
