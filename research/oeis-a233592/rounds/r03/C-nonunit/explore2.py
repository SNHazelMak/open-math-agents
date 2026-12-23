"""Relate U_n, v_n, eta on exact (i)-solutions, including non-unit probes."""
from fractions import Fraction as F
from math import gcd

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

def T_of(prefix):
    al, be, ga, de = 1, 1, 1, 0
    for x in prefix:
        al, be, ga, de = al * x + be, al * x, ga * x + de, ga * x
    return al, be, ga, de

def vseq(word, q):
    L = len(word)
    v = [None] * (L + 3)
    v[L + 2] = (F(1), F(0))
    v[L + 1] = (F(0), F(1))
    for i in range(L, 0, -1):
        b = word[i - 1]
        v[i] = (b * (v[i + 1][0] + v[i + 2][0]), b * (v[i + 1][1] + v[i + 2][1]))
    v[0] = (v[1][0] + v[2][0], v[1][1] + v[2][1])
    return v

def content(u):
    a, b = u
    return gcd(a.numerator, b.numerator) // gcd(a.denominator, b.denominator) if False else None

def gcds(u):
    # return positive gcd of numerators after clearing a common denominator
    den = u[0].denominator * u[1].denominator // gcd(u[0].denominator, u[1].denominator)
    x = u[0].numerator * (den // u[0].denominator)
    y = u[1].numerator * (den // u[1].denominator)
    g = gcd(x, y)
    return g, den, (F(x, g), F(y, g))

def analyze(word, q, a=None):
    v = vseq(word, q)
    L = len(word)
    # rho = -N(v0)/N(v1)
    rho = -norm(v[0], q) / norm(v[1], q)
    print('WORD', word, 'q', q, 'rho', rho)
    # eta
    prefix, t = word[:-1], word[-1]
    al, be, ga, de = T_of(prefix)
    P = 1
    for x in prefix:
        P *= x
    E = al * de + be * ga
    th = F(2 * be * de, t)
    eta = ((E - q * th) / P, th / P)
    print('  eta', eta, 'N', norm(eta, q), 'trace', 2 * eta[0] + q * eta[1])
    # identify if unit power
    u = (F(1), F(0))
    nfound = None
    for n in range(0, 15):
        if u == eta:
            nfound = n
            break
        u = mul(u, (F(1), F(1)), q)
    print('  n', nfound)
    # ratios v_i / v_i'
    for i in range(0, L + 2):
        ratio = div(v[i], conj(v[i], q), q)
        # reduce ratio / eta
        rel = div(ratio, eta, q)
        g, den, prim = gcds(v[i])
        print(f'  v[{i}] content-ish g/den', g, den, 'prim', prim, 'N', norm(v[i], q), 'ratio/eta', rel)
    # Build U_n in Q(omega) with formal a (default 1), sqrt(k)=a*v0/v1 = a*z
    if a is None:
        a = 1
    z = div(v[0], v[1], q)  # sqrt(k)/a_true ; we set sqrt(k) = a*z
    # sqrt(k) = s*(2*omega - q), so s*(2ω - q) = a*z
    # 2 s ω - s q = a z0 + a z1 ω, so 2s = a z1, -s q = a z0
    s = a * z[1] / 2
    print('  s', s, 'check', -s * q, a * z[0])
    # forward y and U
    # y0 = sqrt(k) = a*z
    sqrtk = (a * z[0], a * z[1])
    # But a here is the leading digit b0. For a real orbit b0=a and y0=sqrt(k).
    # U1 = a + sqrt(k)
    U = (a + sqrtk[0], sqrtk[1])
    y = sqrtk  # y0
    print('  U1', U, 'N', norm(U, q))
    for i, b in enumerate(word):
        # y_{i+1} = b / (b + y_i), U_{i+1} = U_i * (b + y_i)
        by = (b + y[0], y[1])
        U = mul(U, by, q)
        y = div((F(b), F(0)), by, q)
        print(f'  U{i+2}', U, 'N', norm(U, q), 'y', y)
    # Compare U_N with v's. N = L+1, U index = L+1 = N, printed as U{i+2} when i=L-1 so U_{L+1}
    UN = U
    print('  UN/v1', div(UN, v[1], q))
    print('  UN/v0', div(UN, v[0], q))
    one = (F(1), F(1))
    print('  UN/(1+w)', div(UN, one, q))
    print('  UN/eta', div(UN, eta, q))
    # also UN * (1+w) / something
    print('  v1/UN', div(v[1], UN, q))
    print('  v0/UN', div(v[0], UN, q))

examples = [
    ([1, 1, 4], 6, 1),
    ([8, 8, 15, 50], 52, 8),
    ([8, 12, 15, 20, 42], 43, 8),
    ([1, 1, 1, 12], 18, 1),
]
for w, q, a in examples:
    analyze(w, q, a)
    print('---')
