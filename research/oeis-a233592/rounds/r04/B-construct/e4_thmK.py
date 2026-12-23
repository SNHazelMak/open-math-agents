"""E4: verify the U_n, V_n factorisations symbolically, and test Theorem K on unit-branch data.
Theorem K: unit branch eta=(1+omega)^n with n = L (mod 2); then every odd prime p | q+4 with p not dividing
P' = b_1...b_{L-1} has p^ceil(v_p(q+4)/2) | n0 (= num(lambda/c)).
"""
import sys, sympy
from math import gcd
from fractions import Fraction as F
from blib import sqsplit, lam, cond_i
from e2_stats import T_of

q = sympy.symbols('q', positive=True)
# --- symbolic check of tau_n +- 2 factorisations and B_n = U_n V_n, and R formulas
tau = [sympy.Integer(2), q+2]
for n in range(2, 13):
    tau.append(sympy.expand((q+2)*tau[-1]-tau[-2]))
A = [sympy.Integer(1)]; B = [sympy.Integer(0)]
for n in range(12):
    A.append(sympy.expand(A[-1]+q*B[-1])); B.append(sympy.expand(A[-2]+(q+1)*B[-1]))
for n in range(1, 13):
    tp, tm = sympy.factor(tau[n]+2), sympy.factor(tau[n]-2)
    if n % 2:
        U2 = sympy.cancel((tau[n]+2)/(q+4)); V2 = sympy.cancel((tau[n]-2)/q)
    else:
        U2 = tau[n]+2; V2 = sympy.cancel((tau[n]-2)/(q*(q+4)))
    U = sympy.sqrt(sympy.factor(U2)); V = sympy.sqrt(sympy.factor(V2))
    U = sympy.factor(U); V = sympy.factor(V)
    assert sympy.expand(U*V - B[n]) == 0, n
    assert sympy.expand(2*A[n]+q*B[n]-tau[n]) == 0
    M = A[n]+q*B[n]
    for eps in (1, -1):
        Pp = M+eps; Pm = A[n]+(q+2)*B[n]-eps
        R = sympy.cancel(q*Pm/Pp)
        if eps == 1:
            Rc = q*V/U if n % 2 else q*(q+4)*V/U
        else:
            Rc = (q+4)*U/V if n % 2 else U/V
        assert sympy.cancel(R-Rc) == 0, (n, eps)
    if n <= 5:
        print('n=%d U=%s V=%s' % (n, U, V))
print('symbolic U/V factorisations and R formulas verified for n=1..12')


def killK(w, q, n0):
    """return the K-forced divisor of n0 (product of p^ceil(v/2) over odd p|q+4, p not | P')."""
    P = 1
    for x in w[:-1]: P *= x
    d = 1
    for p, e in sympy.factorint(q+4).items():
        if p == 2 or P % p == 0: continue
        d *= p**((e+1)//2)
    assert n0 % d == 0, (w, q, n0, d)
    return d


if __name__ == '__main__':
    import ast, glob, os
    SRC = os.path.join('..', '..', 'r01', 'B-chain')
    tot = killed = 0
    for fn in sorted(glob.glob(os.path.join(SRC, 'bs_L*.txt'))):
        for line in open(fn):
            if not line.startswith('('): continue
            w, qq, n, a0 = ast.literal_eval(line.strip())
            if (n - len(w)) % 2: continue
            tot += 1
            d = killK(w, qq, a0)
            if d > w[0]: killed += 1
            else: print('  K does not kill', w, qq, 'n', n, 'n0', a0, 'K-divisor', d)
    print('n = L mod 2 in round-1 n>=2 corpus:', tot, 'killed by K alone:', killed)
    # distinguished branch n=1, L odd, generated directly: q = 2 al de/P', t = 2 be de/P'
    for L, BM in ((5, int(sys.argv[1]) if len(sys.argv) > 1 else 30), (7, 9)):
        tot = killed = 0; worst = None
        def rec(pre):
            global tot, killed, worst
            if len(pre) == L-1:
                al, be, ga, de = T_of(pre)
                P = 1
                for x in pre: P *= x
                if (2*al*de) % P or (2*be*de) % P: return
                qq = 2*al*de//P; t = 2*be*de//P
                if not (pre[-1] <= t < qq): return
                w = tuple(pre)+(t,)
                assert cond_i(w, qq)
                c, u = sqsplit(qq*(qq+4)); n0 = (lam(w, qq)/c).numerator
                tot += 1
                d = killK(w, qq, n0)
                if d > w[0]: killed += 1
                else:
                    r = F(n0, w[0])
                    if worst is None or r < worst[0]: worst = (r, w, qq, n0, d)
                return
            lo = pre[-1] if pre else 1
            for x in range(lo, BM+1): rec(pre+[x])
        rec([])
        print('distinguished L=%d prefix<=%d: %d words, killed by K alone: %d; min n0/b1 among survivors: %s'
              % (L, BM, tot, killed, worst))
