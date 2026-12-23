# Exploratory exact arithmetic: relate eta to backward Z[omega] elements.
from fractions import Fraction as F
from math import gcd

def T_of(prefix):
    al, be, ga, de = 1, 1, 1, 0
    for x in prefix:
        al, be, ga, de = al * x + be, al * x, ga * x + de, ga * x
    return al, be, ga, de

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

def eseq(word, q):
    L = len(word)
    e = [None] * (L + 3)
    e[L + 2] = (F(1), F(0))
    e[L + 1] = (F(0), F(1))
    for i in range(L, 0, -1):
        b = word[i - 1]
        e[i] = (b * (e[i + 1][0] + e[i + 2][0]), b * (e[i + 1][1] + e[i + 2][1]))
    e[0] = (e[1][0] + e[2][0], e[1][1] + e[2][1])
    return e

def eta_of(word, q):
    prefix, t = word[:-1], word[-1]
    al, be, ga, de = T_of(prefix)
    p = 1
    for x in prefix:
        p *= x
    E = al * de + be * ga
    th = F(2 * be * de, t)
    eta = ((E - q * th) / p, th / p)
    return eta, th, E, p, (al, be, ga, de)

def unit_pow(n, q):
    u = (F(1), F(0))
    for _ in range(n):
        u = mul(u, (F(1), F(1)), q)
    return u

def show(word, q):
    eta, th, E, p, T = eta_of(word, q)
    print('WORD', word, 'q', q)
    print('  eta', eta, 'norm', norm(eta, q), 'theta', th, 'E', E, 'P', p, 'T', T)
    # identify power
    u = (F(1), F(0))
    found = None
    for n in range(0, 12):
        if u == eta:
            found = n
            break
        u = mul(u, (F(1), F(1)), q)
    print('  unit power', found)
    e = eseq(word, q)
    for i in range(0, len(word) + 1):
        r = div(e[i], conj(e[i], q), q)  # e/e' has norm (N e)/(N e') = 1 only if we divide by conjugate element
        # actually e/e' = e * (1/e') and N(e/e') = N(e)/N(e') = 1 if N(e')=N(e)
        rr = div(e[i], conj_elem(e[i], q), q)
        print(f'  e[{i}]', e[i], 'N', norm(e[i], q), 'e/e_conj', rr)
    # 2x_1+1 via backward
    # x_L = b*omega/q = (b/2, b/(2q)) in (const, coeff of S) but in omega basis: b*omega/q = (0, b/q)
    x = (F(0), F(word[-1], q))  # x_L
    for b in reversed(word[:-1]):
        # x := b(1 + 1/x)
        ix = div((F(1), F(0)), x, q)
        x = (b * (1 + ix[0]), b * ix[1])
    zeta = (2 * x[0] + 1, 2 * x[1])
    print('  x1', x, 'zeta=2x1+1', zeta, 'N(zeta)', norm(zeta, q))
    # compare zeta with eta and with e ratios
    print('  zeta/eta', div(zeta, eta, q))
    print('  e1/zeta', div(e[1], zeta, q))
    print('  e0/zeta', div(e[0], zeta, q))
    print('  e1/eta', div(e[1], eta, q))
    # also e1 / ((1+w) * something)
    one_w = (F(1), F(1))
    print('  e1/((1+w))', div(e[1], one_w, q))

def conj_elem(u, q):
    return conj(u, q)

examples = [
    ([1, 1, 4], 6),
    ([1, 1, 1, 12], 18),
    ([8, 8, 15, 50], 52),
    ([33, 33, 34, 280], 287),
    ([8, 12, 15, 20, 42], 43),
    ([1, 1, 1, 1, 30], 48),  # may not be a solution; checked below
    ([2, 2, 2, 48], 64),
]
for w, q in examples:
    eta, th, E, p, T = eta_of(w, q)
    if norm(eta, q) != 1:
        print('SKIP not (i)', w, q, 'norm', norm(eta, q))
        continue
    show(w, q)
    print()
