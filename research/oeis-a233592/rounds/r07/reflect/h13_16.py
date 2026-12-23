import sys
sys.path.insert(0, r'..\..\r01\B-chain')
from fractions import Fraction as F
from clean import T_of, lastdigits
# H13/H16: eta for ordered (i)-solutions; is eta always in Z[omega] (power of 1+omega)?


def mul(u, v, q):
    A, B = u; C, D = v
    return (A * C + B * D * q, A * D + B * C + B * D * q)


def norm(u, q):
    A, B = u
    return A * A + q * A * B - q * B * B


L = int(sys.argv[1]); CAP = int(sys.argv[2])
br = {}; ex = []


def rec(prefix):
    if len(prefix) == L - 1:
        al, be, ga, de = T_of(prefix); p = 1
        for x in prefix:
            p *= x
        e_ = al * de + be * ga
        for t, q in lastdigits(prefix):
            th = F(2 * be * de, t)
            eta = ((F(e_) - q * th) / p, th / p)
            assert norm(eta, q) == 1
            if eta[0].denominator == 1 and eta[1].denominator == 1:
                u = (1, 0); n = 0
                while u[1] < eta[1] and n < 60:
                    u = mul(u, (1, 1), q); n += 1
                key = n if u == eta else 'int-nonpower'
            else:
                key = 'NONINTEGRAL'
                ex.append((prefix + [t], q, eta))
            if key not in (1,) and len(ex) < 30 and key != 'NONINTEGRAL':
                ex.append((prefix + [t], q, 'n', key))
            br[key] = br.get(key, 0) + 1
        return
    lo = prefix[-1] if prefix else 1
    for x in range(lo, CAP + 1):
        rec(prefix + [x])


rec([])
print(br)
for e in ex[:12]:
    print(e)
