import sympy as sp
m = sp.symbols('m', integer=True, positive=True)
prefix = [1, m, m, 2*m+3, 2*m+3]
al, be, ga, de = 1, 1, 1, 0
for x in prefix:
    al, be, ga, de = sp.simplify(al*x + be), al*x, sp.simplify(ga*x + de), ga*x
q = 4*(m+1)*(m+3)
# n=2 L even: rho = (be/de)^2 * (q+2)^2 / (q*(q+4))
rho = sp.factor(sp.simplify((be/de)**2 * (q+2)**2 / (q*(q+4))))
print('rho', rho)
print('rho-2', sp.factor(sp.together(rho-2)))
print('rho-3', sp.factor(sp.together(rho-3)))
# also a0 via j formula
# D = q(q+4)
D = sp.factor(q*(q+4))
print('D', D)
