"""Delta-triangles: explicit twin-free 6-word phase obstructions (draft_2, Lemma 6).

Setting (2m, d).  Fix two words a, a' with difference set delta.  For a mask M subset of delta let
a[M] be the word equal to a' on M and to a elsewhere.  For a cut S, the four words
a[M], a[M ^ delta], a[M ^ (delta & S)], a[M ^ (delta & ~S)] form, in any C satisfying (S) that
contains all four, a K22 block on S whose diagonals are {a[M], a[M^delta]} and the swapped pair.
A Delta-triangle is (delta, S1, S2, S3) with g_i = delta & S_i nontrivial and
g1 ^ g2 ^ g3 in {0, delta}; edges P0-P1 on S1, P1-P2 on S2, P2-P0 on S3; its six words a[0], a[delta], a[g1], a[g1^delta], a[g1^g2], a[g1^g2^delta]
give three blocks whose diagonal equations sum (with signs +,+,+ along the triangle) to 0 = 3/2.

Completeness: every Delta-edge stays inside the box prod_{i in delta} {a_i, a'_i} (times the common
symbols off delta), local symbol permutations map any box to the binary box {0,1}^delta x 0 and act
transitively on its complementary pairs, so every Delta-triangle is equivalent to one through
P0 = {a[0], a[delta]}; all cut triples and all three choices of the middle cut are enumerated.

This script (i) lists all Delta-triangle types for (8,4) up to the action of S8 on sites, with and
without the local constraints  min distance >= 3 (H_d3)  and  "no three of the six words agree
off a 4-set" (necessary for (S)); (ii) for each surviving type, builds the six words in Z_4^8
(a = 0, a' = 1...1), recomputes the three blocks from scratch and checks that the signed sum of the
three block equations cancels exactly; (iii) recovers the (4,2) parity triangles as a control.
It proves nothing about whether any (8,4) support contains such a configuration.
"""
from collections import Counter
from itertools import combinations, permutations

N_SITES = 8


def cut_list(n):
    m = n // 2
    return [frozenset(S) for S in combinations(range(n), m) if 0 in S]


def mask_word(mask, n):
    return tuple(1 if i in mask else 0 for i in range(n))


def dist(u, v):
    return sum(a != b for a, b in zip(u, v))


def triangles(n):
    cuts = cut_list(n)
    full = frozenset(range(n))
    out = []
    for k in range(2, n + 1):
        for delta in combinations(range(n), k):
            delta = frozenset(delta)
            for trip in combinations(cuts, 3):
              for mid in range(3):   # the cut used on the edge not incident to P0
                S2 = trip[mid]
                S1, S3 = [S for j, S in enumerate(trip) if j != mid]
                g = [delta & S for S in (S1, S2, S3)]
                if any(not x or x == delta for x in g):
                    continue
                tot = g[0] ^ g[1] ^ g[2]
                if tot and tot != delta:
                    continue
                masks = [frozenset(), delta, g[0], g[0] ^ delta, g[0] ^ g[1], g[0] ^ g[1] ^ delta]
                if len(set(masks)) != 6:
                    continue
                out.append((delta, (S1, S2, S3), masks))
    return out


def local_ok(words, n, dmin):
    m = n // 2
    if any(dist(u, v) < dmin for u, v in combinations(words, 2)):
        return False
    for T in combinations(range(n), m):
        off = [i for i in range(n) if i not in T]
        cnt = Counter(tuple(w[i] for i in off) for w in words)
        if max(cnt.values()) > 2:
            return False
    return True


def canon(delta, cutsS, n):
    """Complete invariant of (delta, {S1, S3}, middle cut S2) under S_n: such a configuration of
    subsets is determined up to S_n by the multiset of site membership vectors; minimise over
    swapping S1 and S3 and over the 2^3 choices of side of each cut."""
    S1, S2, S3 = cutsS
    best = None
    for order in ((S1, S2, S3), (S3, S2, S1)):
        for flips in range(8):
            sides = [S if not flips >> j & 1 else frozenset(range(n)) - S for j, S in enumerate(order)]
            key = tuple(sorted((i in delta,) + tuple(i in S for S in sides) for i in range(n)))
            if best is None or key < best:
                best = key
    return best


def block_equation(x, w, S, C, n):
    """Recompute the block on cut S containing x with diagonal partner w; return the equation."""
    y = tuple(x[i] if i in S else w[i] for i in range(n))   # same S-pattern as x: row partner
    z = tuple(w[i] if i in S else x[i] for i in range(n))   # same S^c-pattern as x: column partner
    assert y in C and z in C and len({x, y, z, w}) == 4
    return {x: 1, w: 1, y: -1, z: -1}


def check_cancellation(words_by_mask, delta, cutsS, masks, n):
    C = set(words_by_mask.values())
    W = lambda M: words_by_mask[M]
    pairs = [(masks[0], masks[1]), (masks[2], masks[3]), (masks[4], masks[5])]
    eqs = []
    for (P, Q), S in zip([(0, 1), (1, 2), (2, 0)], cutsS):
        x, w = W(pairs[P][0]), W(pairs[P][1])
        e = block_equation(x, w, S, C, n)
        # the swapped diagonal must be the next pair of the triangle
        other = {v for v, c in e.items() if c == -1}
        assert other == {W(pairs[Q][0]), W(pairs[Q][1])}
        eqs.append(e)
    # Sig(P0)-Sig(P1) + Sig(P1)-Sig(P2) + Sig(P2)-Sig(P0) = 0, right side 3/2
    tot = Counter()
    for e in eqs:
        for v, c in e.items():
            tot[v] += c
    assert not any(tot.values())
    return len(eqs)


def analyse(n, label):
    tri = triangles(n)
    types = {}
    for delta, cutsS, masks in tri:
        words = [mask_word(M, n) for M in masks]
        key = canon(delta, cutsS, n)
        fib = local_ok(words, n, 1)
        hd3 = local_ok(words, n, 3)
        rec = types.setdefault(key, {"count": 0, "fibre_ok": fib, "fibre_and_Hd3_ok": hd3,
                                     "delta_size": len(delta), "example": (delta, cutsS, masks)})
        rec["count"] += 1
        assert rec["fibre_ok"] == fib and rec["fibre_and_Hd3_ok"] == hd3
    print(label, ": %d labelled triangles, %d types under S_%d" % (len(tri), len(types), n))
    for key, rec in sorted(types.items(), key=lambda kv: (kv[1]["delta_size"], kv[0])):
        delta, cutsS, masks = rec["example"]
        dists = sorted(dist(mask_word(u, n), mask_word(v, n)) for u, v in combinations(masks, 2))
        print("  |delta|=%d labelled=%d fibre-ok=%s fibre+Hd3-ok=%s pair distances %s type %s"
              % (rec["delta_size"], rec["count"], rec["fibre_ok"], rec["fibre_and_Hd3_ok"],
                 dict(Counter(dists)), key))
        if rec["fibre_ok"]:
            wbm = {M: mask_word(M, n) for M in masks}
            check_cancellation(wbm, delta, cutsS, masks, n)
    return types


if __name__ == "__main__":
    t4 = analyse(4, "(4,2) control")
    t8 = analyse(8, "(8,4) binary box (symbols a_i=0, a'_i=1; any a, a' are equivalent by local permutations)")
    surv = [k for k, r in t8.items() if r["fibre_and_Hd3_ok"]]
    print("(8,4) Delta-triangle types compatible with the local fibre bound and (H_d3):", len(surv))
    print("all surviving types: exact signed cancellation of the three recomputed block equations checked")
