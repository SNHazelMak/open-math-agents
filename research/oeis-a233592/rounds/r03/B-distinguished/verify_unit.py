import sys
from fractions import Fraction as F
from math import gcd
import sympy
from explore import dist_words, x1_of

def conts(word):
    al = [1, 1]; ga = [0, 1]; bs = [1] + word
    for j in range(2, len(word)+2):
        al.append(bs[j-1]*al[j-1] + bs[j-2]*al[j-2]); ga.append(bs[j-1]*ga[j-1] + bs[j-2]*ga[j-2])
    return al, ga

def sqdec(n):
    c, u = 1, 1
    for pr, e in sympy.factorint(n).items():
        c *= pr**(e//2); u *= pr**(e % 2)
    return c, u

def data(w, q):
    L = len(w); pre = w[:-1]
    al, ga = conts(pre)
    A, g, a1, g1 = al[L], ga[L], al[L-1], ga[L-1]
    p = 1
    for x in pre[:-1]: p *= x
    c, u = sqdec(q*(q+4))
    if L % 2 == 0:
        r = F(p*c, 2*g*g1)
    else:
        r = F(2*A*a1, p*c*u)
    return dict(L=L, A=A, g=g, a1=a1, g1=g1, p=p, c=c, u=u, r=r, b=pre[-1])

if __name__ == '__main__':
    L = int(sys.argv[1]); B = int(sys.argv[2]); show = int(sys.argv[3]) if len(sys.argv) > 3 else 10
    cnt = 0; rows = []
    for w, q in dist_words(L, B):
        D = data(w, q)
        X, Y = x1_of(w, q)
        r = D['r']; u = D['u']
        # check: rho = r^2 u and X = 1/(rho-1)
        assert X == 1/(r*r*u - 1)
        # unit identity: V_L = al_L + ga_L z1, z1 = sqrt(rho) = r sqrt(u)
        # even: V_L = (p/gam)(1+omega); odd: V_L = (p/al') z1 (1+omega).  Check via components in basis 1, sqrt(u).
        A, g, p, c = D['A'], D['g'], D['p'], D['c']
        # 1+omega = (q+2)/2 + (c/2) sqrt u
        if L % 2 == 0:
            lam = F(p, D['g1'])
            assert A == lam*F(q+2, 2) and g*r == lam*F(c, 2)
        else:
            lam = F(p, D['a1'])
            # z1(1+omega) = r sqrt u ((q+2)/2 + c/2 sqrt u) = r c u/2 + r (q+2)/2 sqrt u
            assert A == lam*r*c*u/2 and g*r == lam*r*F(q+2, 2)
        cnt += 1
        r2 = r.denominator
        rows.append((F(r2, w[0]), w, q, r2, p))
    rows.sort()
    print('L', L, 'B', B, 'words', cnt, 'all identities OK; min r2/b1 =', rows[0][0])
    for fr, w, q, r2, p in rows[:show]:
        f = sympy.factorint(r2)
        tag = {pr: ('2' if pr == 2 else ('p' if p % pr == 0 else 'new')) for pr in f}
        print(float(fr), w, q, 'r2', f, tag)
