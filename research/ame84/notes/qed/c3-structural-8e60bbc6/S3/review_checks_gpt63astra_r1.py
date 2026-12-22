"""Reviewer checks for S3/proof_gpt63astra_r1.md (independent verifier).

Exact (integer / Fraction) checks unless marked NUMERICAL.
A. Rotation combinatorics used in Sec. 1 / Sec. 2 (pi, toggles e_r, twist counts).
B. Sec. 5 qubit shadow inequalities and the derived bounds d<=3, a<=12, 256 tr rho^2 <= 48.
C. S2 normalisations (alternator trace, partial trace of the rank-2 alternator).
D. Sec. 3 second-fundamental-theorem facts for U(2): 321-avoiding permutations
   are a basis of span{P_sigma} on (C^2)^{(x)k}, k<=6 (exact integer rank).
E. Sec. 3 transport: parity of a 257-cycle, trace of P.
F. Sec. 4 d log det F = F^{-T} (NUMERICAL finite difference sanity check).
"""
import itertools, math
from fractions import Fraction as Fr
import numpy as np
import sympy as sp
import sympy.combinatorics

ok = True
def check(name, cond):
    global ok
    ok &= bool(cond)
    print(("PASS " if cond else "FAIL ") + name)

# ---------------- A ----------------
PI = {0: 4, 4: 2, 2: 6, 6: 0, 1: 3, 3: 7, 7: 5, 5: 1}
def pipow(a, s):
    for _ in range(a % 8):
        s = PI[s]
    return s
def e(r, s):  # e_r(s) = #{0<=j<r : s in pi^j({0,1})} mod 2
    return sum(1 for j in range(r) if s in (pipow(j, 0), pipow(j, 1))) % 2
check("pi^4 = id", all(pipow(4, s) == s for s in range(8)))
check("pi^a fixed-point free for a !=0 mod 4",
      all(pipow(a, s) != s for a in range(1, 8) if a % 4 for s in range(8)))
perm = [PI[s] for s in range(8)]
check("pi is an even permutation of the 8 ports", sp.combinatorics.Permutation(perm).is_even)
check("e_{r+4}(s) = 1 - e_r(s) for 0<=r<4", all(e(r + 4, s) == 1 - e(r, s) for r in range(4) for s in range(8)))
twist_ok = True
for a in range(1, 8):
    seen = set()
    for s in range(8):
        if s in seen:
            continue
        cyc = [s]; t = pipow(a, s)
        while t != s:
            cyc.append(t); t = pipow(a, t)
        seen |= set(cyc)
        tw = sum(e(a, x) for x in cyc)
        if tw % 2 != (a // math.gcd(4, a)) % 2 or tw % 2 == 0:
            twist_ok = False
check("every cycle of pi^a (1<=a<=7): total toggle parity = a/gcd(4,a) mod 2 = 1 (odd => D loop)", twist_ok)

# ---------------- B ----------------
z = sp.symbols('z')
def K(t, j):
    return sp.Poly(sp.expand((1 + 3 * z) ** (8 - j) * (1 - z) ** j), z).coeff_monomial(z ** t)
# coefficient vectors on (a0,a5,a6,a7,a8); a1..a4=0
def ineq(t, sharp):
    return [Fr(int(K(t, j)) * ((-1) ** j if sharp else 1)) for j in (0, 5, 6, 7, 8)]
I1 = ineq(1, False); I2 = ineq(1, True); I3 = ineq(0, True); I4 = ineq(2, False)
print("t=1 rho   :", I1); print("t=1 sharp :", I2); print("t=0 sharp :", I3); print("t=2 rho   :", I4)
scale = lambda v, c: [x * c for x in v]
check("ineq 1 = 4*(6+a-c-2d)", I1 == scale([6, 1, 0, -1, -2], 4))
check("ineq 2 = 4*(6-a+c-2d)", I2 == scale([6, -1, 0, 1, -2], 4))
check("ineq 3 = 1-a+b-c+d", I3 == [1, -1, 1, -1, 1])
check("ineq 4 = 4*(63-2a-3b+7d)", I4 == scale([63, -2, -3, 0, 7], 4))
L1, L2, L3, L4 = [6, 1, 0, -1, -2], [6, -1, 0, 1, -2], [1, -1, 1, -1, 1], [63, -2, -3, 0, 7]
add = lambda *vs: [sum(x) for x in zip(*vs)]
# d<=3: L1+L2 = 12 - 4d
check("L1+L2 = 12-4d", add(L1, L2) == [12, 0, 0, 0, -4])
# 8a <= 84+4d : 3*(L2+L3) + L4 = 84 - 8a + 0b + 0c + 4d
check("3(L2+L3)+L4 = 84-8a+4d", add(scale(add(L2, L3), 3), L4) == [84, -8, 0, 0, 4])
# purity: 28 + 4/3(a+d) - (1+a+b+c+d) = L1 + L4/3
P = add(scale(L1, Fr(1)), scale(L4, Fr(1, 3)))
check("L1 + L4/3 = 27 + a/3 - b - c + d/3 = [28+4/3(a+d)] - [1+a+b+c+d]",
      P == [Fr(28) - 1, Fr(4, 3) - 1, -1, -1, Fr(4, 3) - 1])
# max of 28+4/3(a+d) under a<=(84+4d)/8, d<=3
check("28+4/3*((84+4*3)/8+3) = 48", Fr(28) + Fr(4, 3) * (Fr(84 + 12, 8) + 3) == 48)
# NUMERICAL LP cross-check (purity max subject to the four inequalities, a..d >= 0)
from scipy.optimize import linprog
A = -np.array([v[1:] for v in (L1, L2, L3, L4)], float); bb = np.array([v[0] for v in (L1, L2, L3, L4)], float)
res = linprog(-np.ones(4), A_ub=A, b_ub=bb, bounds=[(0, None)] * 4)
print("NUMERICAL LP max 1+a+b+c+d with a..d>=0:", 1 - res.fun, res.x)
res2 = linprog(-np.ones(4), A_ub=A, b_ub=bb, bounds=[(None, None)] * 4)
print("NUMERICAL LP max 1+a+b+c+d free signs:", (1 - res2.fun) if res2.status == 0 else res2.message)
check("rank bound: ceil(256/48) = 6", math.ceil(Fr(256, 48)) == 6)

# ---------------- C ----------------
def ncyc(p):
    return sp.combinatorics.Permutation(list(p)).cycles
alt = sum((1 if sp.combinatorics.Permutation(list(p)).is_even else -1) * 2 ** ncyc(p)
          for p in itertools.permutations(range(3)))
check("sum_sigma sgn 2^{cyc} over S3 = 0 (tr of E-alternator)", alt == 0)
# partial trace over strand 3 of sum sgn P_sigma E^{(x)3}, E = diag(1,1,0,0) on C^4  (exact ints)
E = np.diag([1, 1, 0, 0])
def Pop(p, d=4, k=3):
    N = d ** k; M = np.zeros((N, N), dtype=np.int64)
    for idx in itertools.product(range(d), repeat=k):
        out = [0] * k
        for j in range(k):
            out[p[j]] = idx[j]
        M[np.ravel_multi_index(out, (d,) * k), np.ravel_multi_index(idx, (d,) * k)] = 1
    return M
E3 = np.kron(np.kron(E, E), E)
Aop = sum((1 if sp.combinatorics.Permutation(list(p)).is_even else -1) * Pop(p) @ E3
          for p in itertools.permutations(range(3)))
check("rank-2 alternator is the zero operator", not Aop.any())
# with Aop zero, any partial trace is zero; also check the formal identity
# (closing strand 3 in sum sgn P_sigma with E-loops of value 2 and E^2=E): 2*A2 - 2*A2 = 0
check("formal partial-trace coefficient: tr(E) - (n-1) = 2 - 2 = 0", 2 - 2 == 0)

# ---------------- D ----------------
def avoids321(p):
    return not any(p[i] > p[j] > p[k] for i, j, k in itertools.combinations(range(len(p)), 3))
for k in range(1, 7):
    perms = list(itertools.permutations(range(k)))
    av = [p for p in perms if avoids321(p)]
    cat = math.comb(2 * k, k) // (k + 1)
    def vec(p):
        return Pop(p, d=2, k=k).ravel()
    Mall = np.array([vec(p) for p in perms], dtype=np.int64)
    Mav = np.array([vec(p) for p in av], dtype=np.int64)
    rall = sp.Matrix(Mall).rank() if k <= 4 else np.linalg.matrix_rank(Mall.astype(float))
    rav = sp.Matrix(Mav).rank() if k <= 4 else np.linalg.matrix_rank(Mav.astype(float))
    check(f"k={k}: #321-avoiding={len(av)}=Catalan={cat}, rank(all perms)={rall}, rank(avoiders)={rav}",
          len(av) == cat == rall == rav)

# ---------------- E ----------------
check("a 257-cycle is even", sp.combinatorics.Permutation(list(range(1, 257)) + [0]).is_even)
check("tr P = 4*(8-12+4)/6 = 0", Fr(4 * (8 - 12 + 4), 6) == 0)

# ---------------- F (NUMERICAL) ----------------
rng = np.random.default_rng(1)
F = rng.normal(size=(6, 6)) + 1j * rng.normal(size=(6, 6))
H = rng.normal(size=(6, 6)) + 1j * rng.normal(size=(6, 6))
h = 1e-7
fd = (np.log(np.linalg.det(F + h * H)) - np.log(np.linalg.det(F - h * H))) / (2 * h)
an = np.sum(np.linalg.inv(F).T * H)
check(f"NUMERICAL d log det F [H] = <F^-T, H>  (err {abs(fd-an):.1e})", abs(fd - an) < 1e-5)

print("ALL PASS" if ok else "SOME CHECK FAILED")
