import sympy as sp

b1, b2, b3, b4 = sp.symbols("b1 b2 b3 b4", positive=True, integer=True)
# Big factor of L=5 denominator of rho, from previous run
Big = (
    b1 * b2**2 * b3**2 * b4
    + b1 * b2**2 * b3**2
    + 2 * b1 * b2**2 * b3 * b4
    + b1 * b2**2 * b3
    + b1 * b2**2 * b4
    + 2 * b1 * b2 * b3**2 * b4
    + 2 * b1 * b2 * b3**2
    + 2 * b1 * b2 * b3 * b4
    + b1 * b2 * b3
    + b1 * b3**2 * b4
    + b1 * b3**2
    + b2**2 * b3**2 * b4
    + b2**2 * b3**2
    + 2 * b2**2 * b3 * b4
    + b2**2 * b3
    + b2**2 * b4
    + b2 * b3**2 * b4
    + b2 * b3**2
    + b2 * b3 * b4
    + 2 * b2 * b3
)
print("Big factor", sp.factor(Big))
# collect in b4
print("collect b4", sp.collect(sp.expand(Big), b4))
print("factor collect", sp.factor(sp.collect(sp.expand(Big), b4)))

# Also try to write Big in continuant language by comparing degrees
# Phi * gam / content ?
# Let me rebuild and divide polynomial den by known continuants.
al = [1, 1]
ga = [0, 1]
bs = [1, b1, b2, b3, b4]
for j in range(1, 5):
    al.append(bs[j] * al[j] + bs[j - 1] * al[j - 1])
    ga.append(bs[j] * ga[j] + bs[j - 1] * ga[j - 1])
A, g, ap, gm = al[5], ga[5], al[4], ga[4]
p = b1 * b2 * b3
Phi = sp.expand(A * gm + 2 * p)
print("Phi", sp.factor(Phi))
print("gam", sp.factor(gm))
print("A", sp.factor(A))
print("al'", sp.factor(ap))
print("g", sp.factor(g))
den_u = sp.expand(gm * Phi)
num_u = sp.expand(A * ap * ap)
gcdf = sp.gcd(num_u, den_u)
print("poly gcd", sp.factor(gcdf))
print("den reduced", sp.factor(sp.div(den_u, gcdf)[0]))
