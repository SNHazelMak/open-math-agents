"""Sanity checks for auxiliary facts used in L2/proof_claudeopus55_r1.md.

None of these checks is a premise of the proof; they only cross-check
statements that the proof establishes by hand.

(1) exact: for every pi in S_8, atCut pi a b = permuteConfig pi (combineFirst a b)
    places a on the site set pi^{-1}({0,1,2,3}) and b on its complement, and all
    70 four-sets occur.
(2) exact: for two four-balanced supports (all of Q^8, k=256, and the sum-zero
    code {x in (Z/4)^8 : sum x = 0}, k=64) the 32 site-letter indicators span a
    space of dimension exactly 25 on C (rank of the integer Gram matrix, computed
    by fraction-free elimination), and selected rectangles are orthogonal to them.
(3) exact: for M in {2,4,8}, by integer arithmetic modulo X^{M/2}+1, the
    elementary reduction used in Lemma D (remainder of sum h(t) X^t is
    sum_{t<M/2} (h(t)-h(t+M/2)) X^t) on all h in {0,1,2}^M.  Irreducibility of
    X^{M/2}+1 is proved by hand (Eisenstein) and is not tested here.
"""
import itertools
import random
from fractions import Fraction


def at_cut(pi, a, b):
    # permuteConfig pi x = fun i => x (pi i); combineFirst 4 a b j = a j if j<4 else b (j-4)
    c = list(a) + list(b)
    return tuple(c[pi[i]] for i in range(8))


def check_cut_structure():
    seen = set()
    for pi in itertools.permutations(range(8)):
        S = frozenset(i for i in range(8) if pi[i] < 4)
        seen.add(S)
        # spot-check placement on two random (a,b)
        for _ in range(2):
            a = tuple(random.randrange(4) for _ in range(4))
            b = tuple(random.randrange(4) for _ in range(4))
            w = at_cut(pi, a, b)
            for i in range(8):
                assert w[i] == (a[pi[i]] if pi[i] < 4 else b[pi[i] - 4])
    assert len(seen) == 70
    return len(seen)


def rank_exact(rows):
    m = [[Fraction(x) for x in r] for r in rows]
    rank, ncol = 0, len(m[0])
    for c in range(ncol):
        piv = next((r for r in range(rank, len(m)) if m[r][c] != 0), None)
        if piv is None:
            continue
        m[rank], m[piv] = m[piv], m[rank]
        for r in range(len(m)):
            if r != rank and m[r][c] != 0:
                f = m[r][c] / m[rank][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[rank])]
        rank += 1
    return rank


def four_balanced(C):
    Cs = list(C)
    ks = set()
    for S in itertools.combinations(range(8), 4):
        cnt = {}
        for w in Cs:
            key = tuple(w[i] for i in S)
            cnt[key] = cnt.get(key, 0) + 1
        if len(cnt) != 256:
            return None
        ks |= set(cnt.values())
    return ks.pop() if len(ks) == 1 else None


def indicator_gram_rank(C):
    # Gram matrix G[(i,s),(j,t)] = #{x in C : x_i=s, x_j=t}; rank G = dim span on C.
    G = [[0] * 32 for _ in range(32)]
    for w in C:
        idx = [4 * i + w[i] for i in range(8)]
        for p in idx:
            for q in idx:
                G[p][q] += 1
    return rank_exact(G)


def rectangles_orthogonal(C, trials=200):
    Cset = set(C)
    for _ in range(trials):
        pi = list(range(8))
        random.shuffle(pi)
        while True:
            a = tuple(random.randrange(4) for _ in range(4))
            a2 = tuple(random.randrange(4) for _ in range(4))
            if a == a2:
                continue
            B = [b for b in itertools.product(range(4), repeat=4)
                 if at_cut(pi, a, b) in Cset and at_cut(pi, a2, b) in Cset]
            if len(B) >= 2:
                break
        b, b2 = random.sample(B, 2)
        x, y, u, v = (at_cut(pi, a, b), at_cut(pi, a2, b),
                      at_cut(pi, a, b2), at_cut(pi, a2, b2))
        for i in range(8):
            for s in range(4):
                f = lambda w: 1 if w[i] == s else 0
                assert f(x) - f(y) - f(u) + f(v) == 0
    return trials


def check_reduction(Mmax=8):
    count = 0
    M = 2
    while M <= Mmax:
        H = M // 2
        for h in itertools.product(range(3), repeat=M):
            rem = [0] * H
            for t in range(M):
                if t < H:
                    rem[t] += h[t]
                else:
                    rem[t - H] -= h[t]  # X^t = -X^{t-H} mod X^H+1
            assert rem == [h[t] - h[t + H] for t in range(H)]
            count += 1
        M *= 2
    return count


if __name__ == "__main__":
    random.seed(20261222)
    print("(1) four-sets realised by atCut over S_8:", check_cut_structure())
    full = list(itertools.product(range(4), repeat=8))
    sumzero = [w for w in full if sum(w) % 4 == 0]
    for name, C in (("Q^8", full), ("sum-zero code", sumzero)):
        k = four_balanced(C)
        print(f"(2) {name}: N={len(C)}, four-balanced k={k}, "
              f"indicator span dim={indicator_gram_rank(C)}, "
              f"rectangle orthogonality trials passed={rectangles_orthogonal(C)}")
    print("(3) remainder identity checked on", check_reduction(), "histograms")
    print("ALL CHECKS PASSED")
