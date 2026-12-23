"""Referee: exact audit of C1-C4, C6, C9 on the round-1 unit-branch corpus (bs_L*.txt) and units_L*.txt."""
import ast, pathlib, sys
from fractions import Fraction as F
from math import gcd, isqrt
import sympy

ROOT = pathlib.Path(__file__).resolve().parents[3] / 'r01' / 'B-chain'

def Tm(prefix):
    al, be, ga, de = 1, 1, 1, 0
    for x in prefix:
        al, be, ga, de = al*x + be, al*x, ga*x + de, ga*x
    return al, be, ga, de

def cu(n):
    c = u = 1
    for p, e in sympy.factorint(n).items():
        c *= p**(e//2)
        if e % 2: u *= p
    return c, u

def mul(x, y, q):
    return (x[0]*y[0] + q*x[1]*y[1], x[0]*y[1] + x[1]*y[0] + q*x[1]*y[1])

def norm(x, q):
    return x[0]*x[0] + q*x[0]*x[1] - q*x[1]*x[1]

def unitpow(eta, q):
    cur = (1, 0); n = 0
    while True:
        if cur == eta: return n
        if cur[1] > eta[1] + 5 or n > 60: return None
        cur = mul(cur, (1, 1), q); n += 1

rows = []
for f in sorted(ROOT.glob('bs_L*.txt')):
    for line in f.read_text(encoding='utf-8').splitlines():
        line = line.strip()
        if line.startswith('('):
            word, q, n, a0 = ast.literal_eval(line)
            rows.append((f.name, word, q, n, a0))
print('rows', len(rows))
bad = []
stats = {'n>=2': 0, 'a0>=b1+4': 0, 'u<=cap': [], 'b1=1': 0, 'b1=1 ok': 0, 'hmax': (0, None), 'min a0-b1': None}
for fname, word, q, nfile, a0file in rows:
    L = len(word); pre = word[:-1]; b = word[-1]
    al, be, ga, de = Tm(pre)
    P = 1
    for x in pre: P *= x
    eps = (-1)**L
    assert al*de - be*ga == eps*P
    E = al*de + be*ga
    if q*(E*b + 2*be*de) != 2*al*ga*b*b: bad.append(('(i)', word, q)); continue
    if not (all(word[i] <= word[i+1] for i in range(L-1)) and b < q): bad.append(('order', word)); continue
    th = F(2*be*de, b)
    eta = (F(E) - q*th) / P, th / P
    assert norm(eta, q) == 1
    # C1 identity
    v0 = (al*b, al*b + be); N0 = norm(v0, q)
    lhs = mul(v0, v0, q); r = mul(mul((1, 1), (1, 1), q), eta, q)
    if lhs != (eps*N0*r[0], eps*N0*r[1]): bad.append(('C1', word, q))
    # C2
    Lam = al*b + 2*be; K = ga*b + 2*de
    v1 = (ga*b, ga*b + de)
    if F(N0) != F(eps*P*q*Lam, 2*ga) or F(norm(v1, q)) != F(-eps*P*q*K, 2*al): bad.append(('C2', word, q))
    if F(al*Lam, ga*K) != F(-N0, norm(v1, q)): bad.append(('C2rho', word, q))
    if eta[0].denominator != 1 or eta[1].denominator != 1: bad.append(('nonunit', word, q)); continue
    n = unitpow((int(eta[0]), int(eta[1])), q)
    if n != nfile: bad.append(('n', word, q, n, nfile))
    c, u = cu(q*(q+4))
    # round-1 C1 (ii) rational, independent of C3
    jr = F(al*b*c, q*K)
    a0 = jr.denominator
    # C3 formula
    An, Bn = 1, 0
    for _ in range(n): An, Bn = An + q*Bn, An + (q+1)*Bn
    Mn = An + q*Bn
    j3 = F(be*c*(Mn + eps), q*de*(An + (q+2)*Bn - eps))
    if j3 != jr: bad.append(('C3', word, q))
    if a0 != a0file: bad.append(('a0', word, q, a0, a0file))
    if n == 2:
        j2 = F(be*(q+2), de*c*u) if eps == 1 else F(be*c, de*(q+2))
        if j2 != jr: bad.append(('C3n2', word, q))
        # C4
        h = q - b
        alp, bep, gap, dep = Tm(pre[:-1])
        Ppp = P // pre[-1]
        Nn = bep*gap if eps == 1 else alp*dep
        if F((q+2)*(h+1)) != F(2*Nn, Ppp): bad.append(('C4', word, q))
        if eps == 1 and F(q + h*(q+2)) != F(2*alp*dep, Ppp): bad.append(('C4b', word, q))
    if n >= 2:
        stats['n>=2'] += 1
        b1 = word[0]
        if a0 >= b1 + 4: stats['a0>=b1+4'] += 1
        d = a0 - b1
        if stats['min a0-b1'] is None or d < stats['min a0-b1'][0]: stats['min a0-b1'] = (d, word, q)
        if u <= b1*(b1+2): stats['u<=cap'].append((word, q, u, a0))
        if b1 == 1:
            stats['b1=1'] += 1
            rho = F(al*Lam, ga*K)
            if 1 < rho < 4 and rho.denominator != 1: stats['b1=1 ok'] += 1
        h = q - b
        if h > stats['hmax'][0]: stats['hmax'] = (h, word, q)
print('bad', bad[:20], len(bad))
for k_, v in stats.items(): print(k_, v)
