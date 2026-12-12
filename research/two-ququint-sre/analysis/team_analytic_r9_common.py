"""Team analytic r9 -- common helpers: complexified local residual generators over Q.

Variables: psi(k,x) -> index 5k+x (0..24), phi(k,x) = "conj psi" -> 25+5k+x.
Generators (rational three-matrix residual entries, notebook Round 6):
  B_m(d,d') = sum_{k,s} psi(k+m,s+d) psi(k,s-d) phi(k+m,s+d') phi(k,s-d')
  E_{m,d,d'} = B_m(d,d') - t*N^2*( [d=d'] + [m=0][d=-d'] ),  N = sum_c psi_c phi_c, t = 1/26.
V_l0 = 25*( ||E_0||^2 + 2||E_1||^2 + 2||E_2||^2 ) at phi = conj(psi), ||psi|| = 1.
Polynomials: dict {sorted tuple of variable indices: coefficient}.
"""
from fractions import Fraction
import numpy as np

T = Fraction(1, 26)


def P(k, x):
    return 5 * (k % 5) + (x % 5)


def F(k, x):
    return 25 + 5 * (k % 5) + (x % 5)


def mono(*v):
    return tuple(sorted(v))


def padd(p, key, c):
    v = p.get(key, 0) + c
    if v == 0:
        p.pop(key, None)
    else:
        p[key] = v


N2 = {}
for c in range(25):
    for c2 in range(25):
        padd(N2, mono(c, 25 + c, c2, 25 + c2), Fraction(1))


def gen(m, d, dp):
    p = {}
    for k in range(5):
        for s in range(5):
            padd(p, mono(P(k + m, s + d), P(k, s - d), F(k + m, s + dp), F(k, s - dp)), Fraction(1))
    tgt = (1 if d == dp else 0) + (1 if (m == 0 and (d + dp) % 5 == 0) else 0)
    if tgt:
        for key, c in N2.items():
            padd(p, key, -T * tgt * c)
    return p


GENS = [((m, d, dp), gen(m, d, dp)) for m in range(5) for d in range(5) for dp in range(5)]


def charge(key):
    """torus row charge (5-vector) and three mod-5 characters x, x^2, k*x (psi +, phi -)."""
    row = [0] * 5; a = b = c = 0
    for v in key:
        sgn = 1 if v < 25 else -1
        k, x = divmod(v % 25, 5)
        row[k] += sgn; a += sgn * x; b += sgn * x * x; c += sgn * k * x
    return (tuple(row), a % 5, b % 5, c % 5)


def evalpoly(p, z):
    return sum(complex(float(c)) * np.prod(z[list(key)]) for key, c in p.items())


def V_direct(psi):
    w = np.exp(2j * np.pi / 5); tot = 0.0
    for u2 in range(5):
        for v1 in range(5):
            for v2 in range(5):
                if (u2, v1, v2) == (0, 0, 0): continue
                c = 0
                for k in range(5):
                    for x in range(5):
                        c += np.conj(psi[P(k, x + u2)]) * w ** ((v1 * k + v2 * x) % 5) * psi[P(k, x)]
                tot += (abs(c) ** 2 - 1 / 26) ** 2
    return tot
