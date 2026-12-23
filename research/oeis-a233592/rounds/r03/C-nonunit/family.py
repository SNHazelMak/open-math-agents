"""Identify and verify the visible n=2 family with leading digit 1."""
import sympy as sp

m = sp.symbols('m', integer=True, positive=True)
prefix = [1, m, m, 2*m+3, 2*m+3]
al, be, ga, de = 1, 1, 1, 0
for x in prefix:
    al, be, ga, de = al*x + be, al*x, ga*x + de, ga*x
P = 1
for x in prefix:
    P *= x
E = sp.simplify(al*de + be*ga)
print('al,be,ga,de,P,E', [sp.factor(v) for v in (al, be, ga, de, P, E)])
# n=2 even L=6, E/P = q^2+3q+1
ratio = sp.factor(sp.simplify(E/P))
print('E/P', ratio)
q = sp.symbols('q', integer=True, positive=True)
# solve q^2+3q+1 = ratio
eq = sp.Eq(q**2 + 3*q + 1, ratio)
print(sp.solve(eq, q))

# also try to find t = 2*be*de/(P*(q+2))
# guess q = 8m+4? from data: m=1 q=32; m=2 q=60; m=5 q=192
# 32,60,96,140,192 for m=1..5
# first diff 28,36,44,52 second diff 8
# q = 4 m^2 + 20 m + 8? m=1: 4+20+8=32 yes; m=2: 16+40+8=64 no
# q = 4m^2 + 16m + 12: m=1: 4+16+12=32; m=2: 16+32+12=60; m=3: 36+48+12=96; m=4: 64+64+12=140; m=5: 100+80+12=192. YES
q_guess = 4*m**2 + 16*m + 12
print('ratio vs guess', sp.factor(sp.simplify(ratio - (q_guess**2 + 3*q_guess + 1))))
t = sp.simplify(2*be*de / (P * (q_guess + 2)))
print('t', sp.factor(t))
# data t: m=1:28, m=2:54, m=5:180
# 4m^2+12m+12? m=1:4+12+12=28; m=2:16+24+12=52 close to 54
# 4m^2+14m+10: m=1:4+14+10=28; m=2:16+28+10=54; m=3:36+42+10=88; m=5:100+70+10=180. YES
