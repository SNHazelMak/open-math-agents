"""Referee: independent check of the C3 certificate (3.4) by elimination (pseudo-remainder)."""
from sympy import symbols, prem, expand, together, numer, simplify

x, J, B, z = symbols('x J B z')
Q = (x+B)/J-2                       # from x=(Q+2)J-B
rel = numer(together(x*B-J**2-(Q*z-(z-1)**2)))   # Casoratian (3.2), cleared
C = J*z+J**2-B-1
W = (z+J)**2-(B+1)**2
target = (x-J*z)*W*(x-1)**2 - C*((B+1)*(x-1)-C)*((x-1)**2-(J-z)**2)
r = prem(expand(target), expand(rel), x)
print('rel =', expand(rel))
print('pseudo-remainder of certificate modulo Casoratian relation:', simplify(r))
# rel is linear in x with leading coeff (J*B - z) up to sign; when J*B=z, check directly
r2 = simplify(target.subs(z, J*B))
rel2 = simplify(rel.subs(z, J*B))
print('JB=z case: rel =', rel2, ' target =', expand(r2))
