# Independent brute-force of the final step of T1 (verifier 1).
# Uses exact Hom counts (not the relaxed bounds) for every centre type,
# twist, abelianisation and delta; reports the smallest q left feasible.
import itertools

def hom(L, R):
    return sum(min(x, y) for x in L for y in R)

def partitions_exp(e, r, nmax):
    # multisets of r exponents in [1..e] with max = e, sum <= nmax
    out = []
    for rest in itertools.combinations_with_replacement(range(1, e + 1), r - 1):
        Z = (e,) + tuple(sorted(rest, reverse=True))
        if sum(Z) <= nmax:
            out.append(Z)
    return out

def twists(amax):
    res = []
    for s in range(1, amax + 1):
        for c in itertools.combinations(range(1, amax + 1), s):
            res.append(tuple(sorted(c, reverse=True)))
    return res

def deltas(Z, e):
    # D = set of distinct-order cyclic factors of Z, leaving a 2^e factor in Z(H)
    idx = range(len(Z))
    out = set()
    for s in range(0, len(Z)):
        for c in itertools.combinations(idx, s):
            orders = [Z[i] for i in c]
            if len(set(orders)) != len(orders):
                continue
            rest = [Z[i] for i in idx if i not in c]
            if e not in rest:
                continue
            out.add((len(c), sum(orders)))
    return out

QMAX = 18
feasible = {}
for e in range(2, 9):
    for A in twists(e - 1):
        a = A[0]
        if e < max(3, a + 1):
            continue
        for r in range(2, 7):
            for Z in partitions_exp(e, r, 40):
                n = sum(Z)
                if r == 2:
                    if len(A) != 1:
                        continue
                    k = Z[1]
                    if not (1 <= k <= a < e):
                        continue
                    if k == 1 and e < 4:
                        continue
                ell = hom(A, Z)
                g = 1 if (r == 2 and a == 1) else 0
                if ell + n > QMAX:
                    continue
                for d in range(3, 7):
                    for bs in itertools.product(range(1, 10), repeat=d - 1):
                        if list(bs) != sorted(bs, reverse=True):
                            continue
                        Xab = (max(e, 9),) + bs  # b1 >= e; Hom only sees min(b1,z)=z
                        H = hom(Xab, Z)
                        for (delta, logD) in deltas(Z, e):
                            if r == 2 and delta != 0:
                                continue
                            t = H - delta
                            for v in range(2, 12):
                                qlow = ell + t + v + g
                                if qlow > QMAX:
                                    continue
                                for q in range(qlow, QMAX + 1):
                                    # |X| >= |Y|: log|I| >= q - n
                                    need = q - n
                                    ub = max(h + sum(range(h, v)) for h in range(1, v)) + bs[0] + sum(bs)
                                    if ub >= need:
                                        key = q
                                        feasible.setdefault(key, []).append((e, A, Z, d, bs, delta, v))
for q in sorted(feasible):
    print(q, len(feasible[q]), feasible[q][:3])
print("min feasible q:", min(feasible) if feasible else None)
