"""E8: the two 'ghost' near-miss families found by the relaxed n=2 search (symbolic in m).
G5: prefix (m,2m,2m),        q = 4m(m+2)
G7: prefix (m,2m,2m,2m,2m),  q = 2m(2m+3)^2
On both, with lambda = (q+2) ga'/al' (L odd, n=2) we check rho := q(q+4)/lambda^2 = (m+2)/m, i.e. the radicand class
of the good case with b_1 = m and tail 2m; t is an integer polynomial and r = (P''(q^2+3q+1)-E')/(2 al' ga') is not.
"""
import sympy
from e2_stats import T_of
m = sympy.symbols('m', positive=True, integer=True)
for name, pre, q in (('G5', [m, 2*m, 2*m], 4*m*(m+2)), ('G7', [m, 2*m, 2*m, 2*m, 2*m], 2*m*(2*m+3)**2)):
    al, be, ga, de = [sympy.expand(x) for x in T_of(pre)]
    P = sympy.Mul(*pre)
    N2 = sympy.cancel(2*al*de/P)
    E1 = be*ga + al*de
    hq = sympy.cancel(N2/(q+2))          # = h+1
    lam = sympy.cancel((q+2)*ga/al)
    rho = sympy.factor(q*(q+4)/lam**2)
    num = P*(q**2+3*q+1) - E1
    r = sympy.factor(num/(2*al*ga)); t = sympy.factor(num/(P*(q+2)))
    print(name, ' N2 =', sympy.factor(N2), ' (h+1) = N2/(q+2) =', sympy.factor(hq))
    print('    lambda =', sympy.factor(lam), ' rho = q(q+4)/lambda^2 =', rho)
    print('    r =', r, '  t =', t, '  q - t =', sympy.factor(q - t))
