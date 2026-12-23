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

neg = []
zero = []
n = 0
for q in (5, 8, 15, 30):
    for a in range(1, 8):
        for b in range(1, 8):
            for c in range(1, 8):
                d = defect(q, [a, b, c])
                n += 1
                if d == 0:
                    zero.append((q, a, b, c))
                elif d < 0:
                    neg.append((q, a, b, c, str(d)))
print("checked", n, "zero", zero, "neg", len(neg))
print("neg samples", neg[:8])
# length 4 ordered sample
neg4 = []
for q in (10, 20):
    for a in range(1, 5):
        for b in range(a, 5):
            for c in range(b, 5):
                for dgt in range(c, 5):
                    val = defect(q, [a, b, c, dgt])
                    if val <= 0:
                        neg4.append((q, [a, b, c, dgt], str(val)))
print("len4 nonpositive", neg4[:8], "count", len(neg4))
