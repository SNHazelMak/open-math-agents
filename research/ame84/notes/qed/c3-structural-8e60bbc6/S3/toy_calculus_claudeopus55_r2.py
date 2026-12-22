"""Toy version of the S3 diagram calculus for untwisted complexified AME(n,d).

Exact linear algebra (computer-assisted exact).  For n parties of local dimension d, a closed
diagram with m kets and m bras whose wires join equal site labels is a tuple
(sigma_0,...,sigma_{n-1}) of permutations of {0..m-1}: sigma_s[i] = bra joined to ket i at site s.
Relabelling kets/bras acts by sigma_s -> h sigma_s g^{-1}.

Relations (homogeneous, m pairs throughout):
  * rank:  at one site s, the alternating sum over the (d+1)! re-matchings of d+1 chosen wires
           (the antisymmetrizer of d+1 strands of C^d vanishes) -- analogue of S2;
  * sewing: if ket i and bra j share k >= ceil(n/2) wires, G = d^{-(n-k)} * G' where G' joins
            ket i to bra j at every site and splices the other wires (G' = reduced diagram
            disjoint union one fully joined pair; the latter evaluates to b = <Y,X> = 1) --
            analogue of S1.1 in the homogeneous form (gpt63astra r1, Sec. 3 refinements).
Question: is the all-identity diagram (= b^m) in the span of the relations?  Over Q this is
decided by exact rank comparison.  Every relation vanishes at any complex point (X,Y) of
   sum_{x_A} X(x_A,y) Y(x_A,y') = delta_{yy'} d^{-|A|}   (|A| = floor(n/2)),
so membership is a certificate that no such complex pair exists.

Usage: python toy_calculus_claudeopus55_r2.py n d mmax
"""
import sys, itertools, json, time
from fractions import Fraction

P1 = 2_147_483_647  # prime for the fast modular pass


def compose(a, b):  # (a o b)[i] = a[b[i]]
    return tuple(a[x] for x in b)


def inverse(a):
    r = [0] * len(a)
    for i, x in enumerate(a):
        r[x] = i
    return tuple(r)


def canon(sig, perms_m):
    s0inv = inverse(sig[0])
    taus = [compose(s0inv, s) for s in sig[1:]]  # tau_s = sigma_0^{-1} sigma_s (bra-relabel to make sigma_0 = id)
    best = None
    for g in perms_m:
        gi = inverse(g)
        cand = tuple(compose(g, compose(t, gi)) for t in taus)
        if best is None or cand < best:
            best = cand
    ident = tuple(range(len(sig[0])))
    return (ident,) + best


def build(n, d, m):
    perms_m = list(itertools.permutations(range(m)))
    ident = tuple(range(m))
    reps = {}
    for taus in itertools.product(perms_m, repeat=n - 1):
        c = canon((ident,) + taus, perms_m)
        reps.setdefault(c, len(reps))
    index = reps
    cache = {}

    def idx(sig):
        key = tuple(sig)
        if key not in cache:
            cache[key] = index[canon(key, perms_m)]
        return cache[key]

    rels = []
    kneed = (n + 1) // 2
    # rank relations
    sub = list(itertools.permutations(range(d + 1)))
    def sgn(p):
        s = 1
        p = list(p)
        for i in range(len(p)):
            while p[i] != i:
                j = p[i]; p[i], p[j] = p[j], p[i]; s = -s
        return s
    for G in list(index.keys()):
        for s in range(n):
            for kets in itertools.combinations(range(m), d + 1):
                dests = [G[s][k] for k in kets]
                row = {}
                for p in sub:
                    new = list(G[s])
                    for a, k in enumerate(kets):
                        new[k] = dests[p[a]]
                    sig = list(G); sig[s] = tuple(new)
                    t = idx(sig)
                    row[t] = row.get(t, 0) + sgn(p)
                row = {k: v for k, v in row.items() if v}
                if row:
                    rels.append({k: Fraction(v) for k, v in row.items()})
    # sewing relations
    for G in list(index.keys()):
        for i in range(m):
            for j in range(m):
                k = sum(1 for s in range(n) if G[s][i] == j)
                if k < kneed or k == n:
                    continue
                sig = []
                for s in range(n):
                    new = list(G[s])
                    if G[s][i] != j:
                        src = inverse(G[s])[j]
                        new[src] = G[s][i]
                        new[i] = j
                    sig.append(tuple(new))
                a, b = index[G], idx(sig)
                row = {a: Fraction(1)}
                row[b] = row.get(b, Fraction(0)) - Fraction(1, d ** (n - k))
                row = {kk: v for kk, v in row.items() if v}
                if row:
                    rels.append(row)
    target = index[canon(tuple(ident for _ in range(n)), perms_m)]
    return index, rels, target


def modrank_member(rels, target, ncols, p=P1):
    """Gaussian elimination mod p; returns (rank, target_in_span_mod_p)."""
    pivots = {}  # col -> row(dict)
    def reduce(row):
        row = dict(row)
        while row:
            c = max(row)
            if c in pivots:
                f = row[c]
                pr = pivots[c]
                for k, v in pr.items():
                    row[k] = (row.get(k, 0) - f * v) % p
                    if row[k] == 0:
                        del row[k]
            else:
                return row, c
        return row, None
    for r in rels:
        row = {k: (v.numerator * pow(v.denominator, -1, p)) % p for k, v in r.items()}
        row = {k: v for k, v in row.items() if v}
        row, c = reduce(row)
        if c is not None:
            inv = pow(row[c], -1, p)
            pivots[c] = {k: v * inv % p for k, v in row.items()}
    t, c = reduce({target: 1})
    return len(pivots), (c is None)


def exact_member(rels, target):
    """Exact elimination over Q; returns (rank, member, certificate coefficients or None)."""
    pivots = {}  # col -> (row dict, combo dict over relation indices)
    def reduce(row, combo):
        row = dict(row); combo = dict(combo)
        while row:
            c = max(row)
            if c in pivots:
                f = row[c]
                pr, pc = pivots[c]
                for k, v in pr.items():
                    nv = row.get(k, 0) - f * v
                    if nv:
                        row[k] = nv
                    else:
                        row.pop(k, None)
                for k, v in pc.items():
                    nv = combo.get(k, 0) - f * v
                    if nv:
                        combo[k] = nv
                    else:
                        combo.pop(k, None)
            else:
                return row, combo, c
        return row, combo, None
    for ri, r in enumerate(rels):
        row, combo, c = reduce(r, {ri: Fraction(1)})
        if c is not None:
            inv = 1 / row[c]
            pivots[c] = ({k: v * inv for k, v in row.items()}, {k: v * inv for k, v in combo.items()})
    row, combo, c = reduce({target: Fraction(1)}, {})
    if c is None:
        # target - sum combo_k rel_k = 0  => target = sum (-combo_k)... careful with sign:
        # reduce subtracted f*pivot rows; target == sum_k (-combo[k]) * rel_k is NOT tracked sign-wise,
        # so return combo and verify explicitly below.
        return len(pivots), True, combo
    return len(pivots), False, None


def verify(rels, target, combo, ncols):
    tot = {}
    for k, v in combo.items():
        for c, w in rels[k].items():
            tot[c] = tot.get(c, 0) + v * w
    tot = {c: v for c, v in tot.items() if v}
    return tot


if __name__ == "__main__":
    n, d, mmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    exact_upto = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    for m in range(1, mmax + 1):
        t0 = time.time()
        index, rels, target = build(n, d, m)
        rk, mem = modrank_member(rels, target, len(index))
        out = {"n": n, "d": d, "m": m, "diagrams": len(index), "relations": len(rels),
               "rank_mod_p": rk, "b^m_in_span_mod_p": mem}
        if m <= exact_upto:
            rkq, memq, combo = exact_member(rels, target)
            out["rank_Q"] = rkq
            out["b^m_in_span_Q"] = memq
            if memq:
                tot = verify(rels, target, combo, len(index))
                # tot must be a nonzero multiple of e_target (combo expresses -e_target)
                ok = set(tot) == {target}
                out["certificate_relations_used"] = len(combo)
                out["certificate_check"] = {"only_target_survives": ok, "coefficient": str(tot.get(target))}
                if ok:
                    with open(f"toy_certificate_n{n}_d{d}_m{m}.json", "w") as f:
                        json.dump({"diagrams": {str(v): [list(p) for p in k] for k, v in index.items()},
                                   "target": target,
                                   "relations_used": [{"coef": str(cv), "relation": {str(c): str(w) for c, w in rels[k].items()}}
                                                      for k, cv in combo.items()],
                                   "sum": {str(c): str(w) for c, w in tot.items()}}, f)
        out["seconds"] = round(time.time() - t0, 1)
        print(json.dumps(out), flush=True)
