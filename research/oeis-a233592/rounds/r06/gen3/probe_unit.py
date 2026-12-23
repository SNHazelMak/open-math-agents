"""Are monotone condition-(i) words always unit branches?"""
from fractions import Fraction as F

def search(q, L):
    D = q * (q + 4)
    hits = []
    def rec(prefix, lo):
        if len(prefix) == L:
            # matrix product M_b = [[b,b],[1,0]]
            A, B, C, Dd = 1, 0, 0, 1  # identity, then multiply
            # actually start from first digit
            A, B, C, Dd = prefix[0], prefix[0], 1, 0
            for b in prefix[1:]:
                # M_b * current? digits applied on the right or left?
                # Mapika multiplies in order: product M_{b1} M_{b2} ... 
                # Our chain builds backward, so the word order is prefix[0] first.
                A, B, C, Dd = A * b + B, A * b, C * b + Dd, C * b
            # det = A*Dd - B*C = (-1)^{L-1} * prod?
            E = A * Dd + B * C
            G = 2 * B * Dd
            H = 2 * A * C
            delta = abs(A * Dd - B * C)
            # condition (i) via chain
            u, v = F(q, 2), F(1, 2)
            for b in reversed(prefix):
                nrm = u * u - v * v * D
                iu, iv = u / nrm, -v / nrm
                u, v = b * (1 + iu), b * iv
            x, y = u, v
            if (2 * x + 1) ** 2 - 4 * y * y * D != 1:
                return
            # unit test from nonunit C1 consequence 2, adapted.
            # eta in Z[w] iff b_L P | 2 be de and P | E, where the matrix
            # is through b_{L-1} and b = b_L.
            # Here the whole word is the inner word before t? Our prefix IS
            # the word b1..bL in chain.py indexing, and (i) is on that word
            # with tail q. The unit test needs the split into inner word and
            # last digit. Use last digit as b_L and the matrix of the prefix
            # except the last digit.
            if L < 2:
                return
            inner = prefix[:-1]
            bL = prefix[-1]
            if not inner:
                return
            al, be, ga, de = inner[0], inner[0], 1, 0
            for b in inner[1:]:
                al, be, ga, de = al * b + be, al * b, ga * b + de, ga * b
            P = 1
            for b in inner:
                P *= b
            # Y coefficient of eta is theta/P with theta = 2*be*de/bL
            # eta in Z[w] iff bL * P divides 2*be*de and P divides E_inner
            # where E_inner = al*de + be*ga
            E_in = al * de + be * ga
            unit = (P != 0 and (2 * be * de) % (bL * P) == 0 and E_in % P == 0)
            hits.append((prefix, unit, E_in, P, bL, be, de))
            return
        for b in range(lo, q):
            rec(prefix + [b], b)
    rec([], 1)
    return hits

nonunit = []
total = 0
for L, qmax in ((3, 40), (4, 22)):
    for q in range(2, qmax):
        for h in search(q, L):
            total += 1
            if not h[1]:
                nonunit.append((q, h[0]))
print("hits", total, "nonunit", len(nonunit))
print("nonunit ex", nonunit[:10])
