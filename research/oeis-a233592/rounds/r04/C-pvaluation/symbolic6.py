import sympy as sp

b1, b2, b3, b4, b5 = sp.symbols("b1 b2 b3 b4 b5", positive=True, integer=True)
bs = [b1, b2, b3, b4, b5]
al = [1, 1]
ga = [0, 1]
b = [1] + bs
for j in range(1, 6):
    al.append(sp.expand(b[j] * al[j] + b[j - 1] * al[j - 1]))
    ga.append(sp.expand(b[j] * ga[j] + b[j - 1] * ga[j - 1]))
A, g, ap, gm = al[6], ga[6], al[5], ga[5]
p = b1 * b2 * b3 * b4
Psi = sp.expand(ap * g + 2 * p)
num = sp.expand(ap * Psi)
den = sp.expand(g * gm * gm)
gcdf = sp.gcd(num, den)
print("gcd", sp.factor(gcdf))
red = sp.factor(sp.div(den, gcdf)[0])
print("den reduced", red)
print("--- gam factor", sp.factor(gm))
print("--- g factor", sp.factor(g))
