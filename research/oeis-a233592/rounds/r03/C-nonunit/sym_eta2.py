"""Check candidate identities for eta under (i), including a non-unit example."""
from fractions import Fraction as F
import sympy as sp

def T_of(prefix):
    al, be, ga, de = 1, 1, 1, 0
    for x in prefix:
        al, be, ga, de = al * x + be, al * x, ga * x + de, ga * x
    return al, be, ga, de

def v0_of(word, q):
    # only need v0 = (al_full * b + ..., ) from full matrix including last digit
    # Use recurrence
    L = len(word)
    v = [None] * (L + 3)
    v[L + 2] = (F(1), F(0))
    v[L + 1] = (F(0), F(1))
    for i in range(L, 0, -1):
        b = word[i - 1]
        v[i] = (b * (v[i + 1][0] + v[i + 2][0]), b * (v[i + 1][1] + v[i + 2][1]))
    v[0] = (v[1][0] + v[2][0], v[1][1] + v[2][1])
    return v

def mul(u, v, q):
    A, B = u
    C, D = v
    return (A * C + B * D * q, A * D + B * C + B * D * q)

def conj(u, q):
    A, B = u
    return (A + B * q, -B)

def norm(u, q):
    A, B = u
    return A * A + q * A * B - q * B * B

def div(u, v, q):
    n = norm(v, q)
    w = mul(u, conj(v, q), q)
    return (F(w[0], n), F(w[1], n))

def eta_of(word, q):
    prefix, t = word[:-1], word[-1]
    al, be, ga, de = T_of(prefix)
    P = 1
    for x in prefix:
        P *= x
    E = al * de + be * ga
    th = F(2 * be * de, t)
    return ((E - q * th) / P, th / P), (al, be, ga, de, P, E, th)

def check(word, q):
    eta, meta = eta_of(word, q)
    v = v0_of(word, q)
    L = len(word)
    eps = 1 if L % 2 == 0 else -1
    one2 = (F(q + 1), F(q + 2))
    # predicted v0/v0' = eps * (1+w)^2 * eta
    pred = mul(mul((F(eps), F(0)), one2, q), eta, q)
    actual = div(v[0], conj(v[0], q), q)
    print('WORD', word, 'q', q, 'L', L)
    print('  eta', eta, 'Neta', norm(eta, q))
    print('  pred', pred)
    print('  actual', actual)
    print('  match', pred == actual)
    # also try other small corrections: eps*(1+w)^k * eta for k=0,1,2,3 and both signs
    ratio = actual
    target = div(ratio, eta, q)
    print('  (v0/v0\')/eta', target)
    u = (F(1), F(0))
    one = (F(1), F(1))
    for k in range(0, 6):
        if u == target or mul((F(-1), F(0)), u, q) == target:
            print('  equals', '(-1)^?' , '(1+w)^', k)
        u = mul(u, one, q)

examples = [
    ([1, 1, 4], 6),
    ([8, 8, 15, 50], 52),
    ([8, 12, 15, 20, 42], 43),
    ([1, 1, 1, 12], 18),
    ([8, 3, 1, 21], 36),  # unordered nonunit
    ([33, 33, 34, 280], 287),
]
for w, q in examples:
    eta, _ = eta_of(w, q)
    if norm(eta, q) != 1:
        print('not (i)', w, q, norm(eta, q))
        continue
    check(w, q)
    print('---')

# Symbolic proof attempt with eps**2 = 1 and ga eliminated, then (i) eliminated.
print('SYMBOLIC')
al, be, de, b, q, P = sp.symbols('al be de b q P', positive=True)
eps = sp.symbols('eps')
ga = (al * de - eps * P) / be
E = al * de + be * ga
theta = 2 * be * de / b
N0 = (al * b) ** 2 - al * b * be * q - be ** 2 * q
X = (E - q * theta) / P
Y = theta / P
# (v0/v0') coeffs * N0 should equal eps*(1+w)^2*eta * N0
num_c = (al * b) ** 2 + q * (al * b + be) ** 2
num_w = 2 * (al * b) * (al * b + be) + q * (al * b + be) ** 2
c1 = (q + 1) * X + q * (q + 2) * Y
c2 = (q + 2) * X + (q ** 2 + 3 * q + 1) * Y
# difference num - eps*(c)*N0, clear denominators
dc = sp.together(num_c - eps * c1 * N0)
dw = sp.together(num_w - eps * c2 * N0)
dc = sp.simplify(sp.expand(dc * P * b * be))
dw = sp.simplify(sp.expand(dw * P * b * be))
# (i) polynomial cleared
i_poly = sp.expand(q * 2 * be * de * (2 * be * de + E * b) - b ** 2 * (E ** 2 - P ** 2))
i_poly = sp.expand(i_poly * be)  # clear ga denominator already in E? E has /be
# recompute i_poly carefully
E2 = sp.together(E)
i_poly = sp.expand(sp.together(q * theta * (theta + E) - (E ** 2 - P ** 2)) * b ** 2 * be ** 2)
i_poly = sp.factor(sp.simplify(i_poly.subs(eps ** 2, 1)))
print('i', i_poly)
dc1 = sp.factor(sp.simplify(dc.subs(eps ** 2, 1)))
dw1 = sp.factor(sp.simplify(dw.subs(eps ** 2, 1)))
print('dc', dc1)
print('dw', dw1)
# quotient
print('dc/i', sp.factor(sp.simplify(dc1 / i_poly)))
print('dw/i', sp.factor(sp.simplify(dw1 / i_poly)))
