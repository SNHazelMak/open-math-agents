"""Lambda sequence on genuine rational tails (condition (i) words)."""
from fractions import Fraction as F

def chain_states(q, digs):
    """digs = b1..b_{N-1}, tail q. Return states from index 1 through N, as (X,Y) in x=X+Y*alpha? 
    We'll return (lam, Y) using S-basis: x = (Y/2)*(S+lam), stored as (rational_part_of_1, coeff_of_S).
    Represent x = u + v S, S^2 = q(q+4).
    alpha = (q+S)/2, so u + v S = X + Y alpha = X + Y q/2 + Y S/2
    hence Y = 2v, X = u - v q, lam = 2X/Y + q = X/v + q = u/v - q + q = u/v.
    So lam = u/v if v!=0. Beautiful: if x = u + v S then lambda = u/v.
    """
    D = q * (q + 4)
    # start at alpha = q/2 + S/2, so u=q/2, v=1/2, lam = u/v = q
    u, v = F(q, 2), F(1, 2)
    states = [(u, v, u / v)]  # tail, index N
    for b in reversed(digs):
        # r = b(1 + 1/r)
        # 1/r = (u - v S)/(u^2 - v^2 D)
        nrm = u * u - v * v * D
        iu, iv = u / nrm, -v / nrm
        u, v = b * (1 + iu), b * iv
        states.append((u, v, u / v if v else None))
    states.reverse()  # now index 1 .. N if digs are b1..b_{N-1}
    return states

words = [
    (6, [1, 1, 4]),
    (10, [1, 2, 8]),
    (14, [1, 3, 12]),
    (18, [1, 1, 1, 12]),
    (30, [1, 1, 2, 24]),
]
# also family (1,m,4m), q=4m+2
for m in (1, 2, 3, 5, 8):
    words.append((4 * m + 2, [1, m, 4 * m]))

print("lam = u/v for x=u+v S")
for q, digs in words:
    st = chain_states(q, digs)
    lams = [str(s[2]) for s in st]
    # monotone?
    vals = [s[2] for s in st]
    mono = all(vals[i] <= vals[i + 1] for i in range(len(vals) - 1))
    # all <= q?
    leq = all(s[2] <= q for s in st)
    # denominators
    dens = [s[2].denominator for s in st]
    print(f"q={q} digs={digs} mono={mono} leq_q={leq}")
    print("  lam", lams, "dens", dens)
