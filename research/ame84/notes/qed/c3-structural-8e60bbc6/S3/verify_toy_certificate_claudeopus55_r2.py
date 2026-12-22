"""Independent verification of the toy certificates produced by toy_calculus_claudeopus55_r2.py.

(1) STRUCTURAL, exact (Fractions): every relation used in the certificate is re-classified from
    scratch as either
      - a rank relation: d+1 wires at one site of a base diagram, alternating sum over the
        (d+1)! re-matchings, coefficients +-1 (terms merged after canonicalisation), or
      - a sewing relation: G - d^{-(n-k)} G', where some ket i / bra j of G share k >= ceil(n/2)
        wires and G' is the splice (ket i joined to bra j at every site),
    with orbit equality tested by brute force over ALL ket and bra relabellings (independent of the
    sigma_0 = id canonical form used by the generator).  Then sum(coef * relation) is recomputed
    exactly and must equal a nonzero multiple of the all-identity diagram (= b^m).
(2) NUMERICAL semantics checks (not part of the proof; they test that the formal rules mean what is
    claimed):
      - rank relations of the certificate vanish on random complex (X, Y) (an identity);
      - the generator's sewing and rank relations for AME(6,2), m = 3, vanish at the numerical
        AME(6,2) pair control_pair_n6_d2.npy (loss ~1e-30).
Usage: python verify_toy_certificate_claudeopus55_r2.py
"""
import json, itertools, sys
from fractions import Fraction
import numpy as np

sys.path.insert(0, ".")
import toy_calculus_claudeopus55_r2 as gen  # used ONLY for the numerical check (2b)


def inv(a):
    r = [0] * len(a)
    for i, x in enumerate(a):
        r[x] = i
    return tuple(r)


def orbit_key(sig):
    """Lexicographically least relabelling over all (ket g, bra h): sigma_s -> h sigma_s g^{-1}."""
    m = len(sig[0])
    best = None
    for g in itertools.permutations(range(m)):
        gi = inv(g)
        for h in itertools.permutations(range(m)):
            cand = tuple(tuple(h[s[gi[i]]] for i in range(m)) for s in sig)
            if best is None or cand < best:
                best = cand
    return best


def sgn(p):
    p = list(p); s = 1
    for i in range(len(p)):
        while p[i] != i:
            j = p[i]; p[i], p[j] = p[j], p[i]; s = -s
    return s


def check_cert(fname, n, d):
    C = json.load(open(fname))
    diag = {int(k): tuple(tuple(p) for p in v) for k, v in C["diagrams"].items()}
    key = {k: orbit_key(v) for k, v in diag.items()}
    m = len(diag[0][0])
    kneed = (n + 1) // 2
    n_rank = n_sew = 0
    total = {}
    for item in C["relations_used"]:
        coef = Fraction(item["coef"])
        rel = {int(k): Fraction(v) for k, v in item["relation"].items()}
        ok = False
        # sewing?
        relk0 = {}
        for t, v in rel.items():
            relk0[key[t]] = relk0.get(key[t], 0) + v
        relk0 = {kk: v for kk, v in relk0.items() if v}
        if len(relk0) <= 2:
            for A in rel:
                G = diag[A]
                for i in range(m):
                    for j in range(m):
                        k = sum(1 for s in range(n) if G[s][i] == j)
                        if k < kneed or k == n:
                            continue
                        new = []
                        for s in range(n):
                            row = list(G[s])
                            if G[s][i] != j:
                                src = inv(G[s])[j]
                                row[src] = G[s][i]; row[i] = j
                            new.append(tuple(row))
                        exp = {key[A]: Fraction(1)}
                        kb = orbit_key(tuple(new))
                        exp[kb] = exp.get(kb, 0) - Fraction(1, d ** (n - k))
                        exp = {kk: v for kk, v in exp.items() if v}
                        if set(exp) == set(relk0):
                            ratios = {relk0[kk] / exp[kk] for kk in exp}
                            if len(ratios) == 1:
                                ok = True
            if ok:
                n_sew += 1
        if not ok:
            # rank: find base diagram among terms, site, d+1 kets reproducing rel up to overall sign
            for base in rel:
                G = diag[base]
                for s in range(n):
                    for kets in itertools.combinations(range(m), d + 1):
                        dests = [G[s][q] for q in kets]
                        acc = {}
                        for p in itertools.permutations(range(d + 1)):
                            row = list(G[s])
                            for a_, q in enumerate(kets):
                                row[q] = dests[p[a_]]
                            sig = list(G); sig[s] = tuple(row)
                            kk = orbit_key(tuple(sig))
                            acc[kk] = acc.get(kk, 0) + sgn(p)
                        acc = {kk: v for kk, v in acc.items() if v}
                        relk = {}
                        for t, v in rel.items():
                            relk[key[t]] = relk.get(key[t], 0) + v
                        for sign in (1, -1):
                            if acc == {kk: sign * v for kk, v in relk.items()}:
                                ok = True
                        if ok: break
                    if ok: break
                if ok: break
            if ok:
                n_rank += 1
        assert ok, ("unrecognised relation", item)
        for t, v in rel.items():
            total[key[t]] = total.get(key[t], 0) + coef * v
    total = {k: v for k, v in total.items() if v}
    ident = tuple(tuple(range(m)) for _ in range(n))
    assert set(total) == {orbit_key(ident)}, total
    return {"file": fname, "relations": len(C["relations_used"]), "sewing": n_sew, "rank": n_rank,
            "surviving": "all-identity diagram (b^m)", "coefficient": str(total[orbit_key(ident)])}


def evaluate(sig, X, Y, n, m):
    letters = iter("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ")
    lab = {(i, s): next(letters) for i in range(m) for s in range(n)}
    terms, ops = [], []
    for i in range(m):
        terms.append("".join(lab[(i, s)] for s in range(n))); ops.append(X)
    for j in range(m):
        terms.append("".join(lab[(inv(sig[s])[j], s)] for s in range(n))); ops.append(Y)
    return np.einsum(",".join(terms) + "->", *ops, optimize="greedy")


def numeric_rank_check(fname, n, d, seed=1):
    C = json.load(open(fname))
    diag = {int(k): tuple(tuple(p) for p in v) for k, v in C["diagrams"].items()}
    m = len(diag[0][0])
    rng = np.random.default_rng(seed)
    X = rng.normal(size=(d,) * n) + 1j * rng.normal(size=(d,) * n)
    Y = rng.normal(size=(d,) * n) + 1j * rng.normal(size=(d,) * n)
    vals = {k: evaluate(v, X, Y, n, m) for k, v in diag.items()}
    worst = 0.0; cnt = 0
    for item in C["relations_used"]:
        rel = {int(k): Fraction(v) for k, v in item["relation"].items()}
        if any(v.denominator != 1 for v in rel.values()):
            continue  # sewing relation: only valid on the AME variety
        tot = sum(float(v) * vals[k] for k, v in rel.items())
        scale = sum(abs(float(v) * vals[k]) for k, v in rel.items())
        worst = max(worst, abs(tot) / scale); cnt += 1
    return {"file": fname, "rank_relations_tested": cnt, "max_relative_value": worst}


def numeric_generator_check_ame62():
    pair = np.load("control_pair_n6_d2.npy")
    X, Y = pair[0], pair[1]
    n, d, m = 6, 2, 3
    index, rels, target = gen.build(n, d, m)
    rev = {v: k for k, v in index.items()}
    vals = {k: evaluate(rev[k], X, Y, n, m) for k in rev}
    worst = 0.0
    for r in rels:
        tot = sum(float(v) * vals[k] for k, v in r.items())
        worst = max(worst, abs(tot))
    return {"AME(6,2) numerical pair": "control_pair_n6_d2.npy", "b": complex(np.vdot(Y.conj(), X)).real,
            "relations": len(rels), "max_abs_relation_value": worst,
            "abs_value_of_b^3_diagram": abs(vals[target])}


if __name__ == "__main__":
    for f, n, d in (("toy_certificate_n4_d2_m3.json", 4, 2), ("toy_certificate_n7_d2_m3.json", 7, 2)):
        print(json.dumps(check_cert(f, n, d)), flush=True)
        print(json.dumps(numeric_rank_check(f, n, d)), flush=True)
    print(json.dumps(numeric_generator_check_ame62()), flush=True)
