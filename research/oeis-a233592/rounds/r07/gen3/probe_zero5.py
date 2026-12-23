from fractions import Fraction as F

def mul(u, v, q):
    a, b = u
    c, d = v
    return (a*c - 4*b*d, a*d + b*c + b*d*(2*q+4))

def inv(u, q):
    a, b = u
    nrm = a*a + a*b*(2*q+4) + 4*b*b
    return ((a + b*(2*q+4))/nrm, -b/nrm)

def defect(q, digits):
    y = (F(q+1), F(-1, 2))
    for b in reversed(digits):
        y1 = (y[0]+1, y[1])
        y = mul((F(b), F(0)), mul(y1, inv(y, q), q), q)
    return y[0] + y[1]*(q+2)

zeros = []
n = 0
# ordered length 4, digits < q, q<=12, digits<=6
for q in range(4, 14):
    for a in range(1, min(q, 7)):
        for b in range(a, min(q, 7)):
            for c in range(b, min(q, 7)):
                for d in range(c, min(q, 7)):
                    n += 1
                    if defect(q, [a, b, c, d]) == 0:
                        zeros.append((q, a, b, c, d))
print("checked", n, "zeros", zeros)
