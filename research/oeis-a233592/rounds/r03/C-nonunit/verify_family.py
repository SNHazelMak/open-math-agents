"""Independent exact checks for the L=6 n=2 family and the eta identity on samples."""
from fractions import Fraction as F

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

def check_family(m):
    prefix = [1, m, m, 2 * m + 3, 2 * m + 3]
    q = 4 * (m + 1) * (m + 3)
    t = 2 * (m + 1) * (2 * m + 5)
    assert 1 <= m <= 2 * m + 3 <= t < q
    al, be, ga, de = T_of(prefix)
    P = 1
    for x in prefix:
        P *= x
    E = al * de + be * ga
    assert E == P * (q * q + 3 * q + 1)
    assert 2 * be * de == t * P * (q + 2)
    rho = F(be, de) ** 2 * F((q + 2) ** 2, q * (q + 4))
    expect = F((m + 1) * (2 * m + 5) ** 2, (m + 2) ** 2 * (m + 3))
    assert rho == expect
    assert rho.denominator % (m + 2) ** 2 == 0
    assert rho not in (2, 3)
    # eta is (1+w)^2
    th = F(2 * be * de, t)
    eta = ((E - q * th) / P, th / P)
    assert eta == (q + 1, q + 2)
    assert norm(eta, q) == 1

def check_identity(word, q):
    prefix, b = word[:-1], word[-1]
    al, be, ga, de = T_of(prefix)
    P = 1
    for x in prefix:
        P *= x
    E = al * de + be * ga
    th = F(2 * be * de, b)
    eta = ((F(E) - q * th) / P, th / P)
    assert norm(eta, q) == 1
    L = len(word)
    eps = 1 if L % 2 == 0 else -1
    v0 = (al * b, al * b + be)
    ratio = div(v0, conj(v0, q), q)
    one2 = (F(q + 1), F(q + 2))
    pred = mul(mul((F(eps), F(0)), one2, q), eta, q)
    assert ratio == pred

for m in range(1, 41):
    check_family(m)
check_identity([1, 1, 4], 6)
check_identity([8, 8, 15, 50], 52)
check_identity([8, 3, 1, 21], 36)  # unordered nonunit
check_identity([8, 12, 15, 20, 42], 43)
check_identity([1, m, m, 2 * m + 3, 2 * m + 3, 2 * (m + 1) * (2 * m + 5)], 4 * (m + 1) * (m + 3))
print("all family and identity checks passed")
