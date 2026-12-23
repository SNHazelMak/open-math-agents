"""Search small ordered preimages with A+B(q+2)=0."""
from fractions import Fraction as F

def mul(u, v, q):
    a, b = u
    c, d = v
    return (a*c - 4*b*d, a*d + b*c + b*d * (2*q + 4))

def inv(u, q):
    a, b = u
    nrm = a*a + a*b*(2*q+4) + 4*b*b
    return ((a + b*(2*q+4))/nrm, -b/nrm)

def preimage(y, b, q):
    # x = b (y+1) / y
    y1 = (y[0] + 1, y[1])
    return mul((F(b), F(0)), mul(y1, inv(y, q), q), q)

def search():
    y = preimage((F(5), F(-1, 2)), 2, 4)
    y = preimage(y, 1, 4)
    print("good-case check", y, "trace", y[0] + y[1] * 6)
    hits = []
    for q in range(2, 36):
        alpha = (F(q+1), F(-1, 2))
        def rec(word, y):
            if len(word) >= 2:
                A, B = y
                if B != 0 and A + B * (q + 2) == 0:
                    hits.append((q, tuple(word), str(A), str(B)))
            if len(word) >= 3:
                return
            lo = word[-1] if word else 1
            for b in range(lo, min(q, 15)):
                rec(word + [b], preimage(y, b, q))
        rec([], alpha)
    from collections import Counter
    print("hits", len(hits), Counter(len(h[1]) for h in hits))
    long = [h for h in hits if len(h[1]) >= 3]
    print("long", long[:10])

if __name__ == "__main__":
    search()
