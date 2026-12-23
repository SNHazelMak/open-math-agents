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

bad = []
n = 0
for q in range(2, 18):
    for a in range(1, q):
        for b in range(1, q):
            for c in range(1, q):
                n += 1
                d = defect(q, [a, b, c])
                if d <= 0:
                    bad.append((q, a, b, c, str(d)))
                    if len(bad) > 12:
                        break
            if len(bad) > 12:
                break
        if len(bad) > 12:
            break
print("checked", n, "nonpositive", len(bad))
print(bad[:12])
