"""Verifier check for S2 proof_gpt63astra_r1.md (computer-assisted exact).

1. Builds the 48 formal open-wire maps C_{sigma,b}: H^{(x)3} -> H^{(x)3}, source j
   labelled D^{b_j} and sent to destination sigma(j), as 64x64 integer matrices.
2. Computes the exact rank of their span (sympy, over Q) -> kernel dimension
   (claimed: exactly 2), and checks the two claimed relations
   sum_sigma sum_b sgn(sigma) eps^{|b|} C_{sigma,b} = 0 for eps = +-1.
3. Checks the kernel is spanned by those two relations (exact nullspace).
4. Normalization control from plan.md: 4^-3 (2^3 - 3*2^2 + 2*2) = 0.
"""
import itertools
import sympy as sp

D = [1, 1, -1, -1]
PERMS = list(itertools.permutations(range(3)))


def sgn(p):
    return sp.combinatorics.Permutation(list(p)).signature()


def idx(t):
    return t[0] * 16 + t[1] * 4 + t[2]


cols, keys = [], []
for s in PERMS:
    for b in itertools.product((0, 1), repeat=3):
        vec = [0] * 4096
        for x in itertools.product(range(4), repeat=3):
            y = [None] * 3
            c = 1
            for j in range(3):
                y[s[j]] = x[j]
                c *= D[x[j]] ** b[j]
            vec[idx(tuple(y)) * 64 + idx(x)] += c
        cols.append(vec)
        keys.append((s, b))

M = sp.Matrix(cols).T  # 4096 x 48
r = M.rank()
print("rank of span of 48 maps:", r, " kernel dim:", 48 - r)

rels = []
for eps in (1, -1):
    coeff = sp.Matrix([sgn(s) * eps ** sum(b) for (s, b) in keys])
    z = M * coeff
    print(f"eps={eps:+d}: relation gives zero map:", all(v == 0 for v in z))
    rels.append(coeff)

ns = M.nullspace()
R = sp.Matrix.hstack(*rels)
print("nullspace dim:", len(ns),
      " spanned by the two relations:",
      sp.Matrix.hstack(R, *ns).rank() == R.rank() == 2)

ctrl = sp.Rational(1, 64) * (2 ** 3 - 3 * 2 ** 2 + 2 * 2)
print("normalization control value:", ctrl)
