"""Control for L2: the fixed-moment formula on genuine AME states (exact integers).

For a pure AME(n,d) state psi and every g in S_3^n, lemma L2 (part B) proves
    <psi^{(x)3}| W_g |psi^{(x)3}> = d^{-k_r(g) - min(h_r(g), n - h_r(g))}
whenever g moves copy r on k_r(g) <= floor(n/2) sites, and the same value for
every element of the S_3 wr Z_2 orbit of its multiplicity vector.  This script
checks those identities on AME(4,3), AME(5,2), AME(6,2) with integer amplitudes
(computer-assisted exact).  It is a sanity control, not part of the proof.
Run: python -B l2_ame_controls.py
"""

from fractions import Fraction
from itertools import combinations, product

import numpy as np

E, R, S = (0, 1, 2), (1, 2, 0), (1, 0, 2)


def mul(p, q):
    return tuple(p[q[j]] for j in range(3))


def inv(p):
    out = [0, 0, 0]
    for j in range(3):
        out[p[j]] = j
    return tuple(out)


R2 = mul(R, R)
LETTERS = [E, R, R2, S, mul(R, S), mul(R2, S)]
IDX = {p: i for i, p in enumerate(LETTERS)}


def deletion(p, r):
    if p[r] == r:
        moved, q = False, {j: p[j] for j in range(3) if j != r}
    else:
        a = inv(p)[r]
        moved = True
        q = {j: (p[r] if j == a else p[j]) for j in range(3) if j != r}
    return moved, any(q[j] != j for j in q)


def k_h(g, r):
    k = sum(deletion(p, r)[0] for p in g)
    h = sum(deletion(p, r)[1] for p in g)
    return k, h


# group S_3 wr Z_2 on letters (left/right multiplication and inversion)
gens = [tuple(IDX[mul(p, x)] for x in LETTERS) for p in LETTERS]
gens += [tuple(IDX[mul(x, inv(p))] for x in LETTERS) for p in LETTERS]
gens.append(tuple(IDX[inv(x)] for x in LETTERS))
group, frontier = {tuple(range(6))}, [tuple(range(6))]
while frontier:
    new = []
    for t in frontier:
        for s in gens:
            c = tuple(s[t[i]] for i in range(6))
            if c not in group:
                group.add(c)
                new.append(c)
    frontier = new
assert len(group) == 72


def fixed_exponent(g, n):
    """Exponent from any orbit element / replica meeting k_r <= floor(n/2)."""
    exps = set()
    idx = [IDX[p] for p in g]
    for t in group:
        h_word = [LETTERS[t[i]] for i in idx]
        for r in range(3):
            k, h = k_h(h_word, r)
            if k <= n // 2:
                exps.add(k + min(h, n - h))
    assert len(exps) <= 1
    return exps.pop() if exps else None


def moment(T3, g, n):
    """Integer <T^{(x)3}| W_g |T^{(x)3}> for a real integer tensor T (T3 = T^{(x)3})."""
    axes = []
    for c in range(3):
        for i in range(n):
            axes.append(inv(g[i])[c] * n + i)
    return int((T3 * np.transpose(T3, axes)).sum())


def check_ame(T, d, n):
    norm = int((T * T).sum())
    for size in range(1, n // 2 + 1):
        for A in combinations(range(n), size):
            Ac = [i for i in range(n) if i not in A]
            M = np.transpose(T, list(A) + Ac).reshape(d ** size, -1)
            G = M @ M.T
            assert (G * d ** size == norm * np.eye(d ** size, dtype=np.int64)).all()
    return norm


def run(name, T, d, n, all_words):
    norm = check_ame(T, d, n)
    words = list(product(LETTERS, repeat=n)) if all_words else None
    if not all_words:                # one word per multiplicity vector
        seen, words = set(), []
        for w in product(range(6), repeat=n):
            key = tuple(sorted(w))
            if key not in seen:
                seen.add(key)
                words.append(tuple(LETTERS[i] for i in w))
    T3 = np.multiply.outer(np.multiply.outer(T, T), T)
    nfix = nfree = 0
    free_vals = {}
    for g in words:
        val = Fraction(moment(T3, g, n), norm ** 3)
        e = fixed_exponent(g, n)
        if e is None:
            nfree += 1
            key = tuple(sorted(IDX[p] for p in g))
            free_vals.setdefault(key, set()).add(val)
        else:
            assert val == Fraction(1, d ** e), (g, val, e)
            nfix += 1
    print(f"{name}: AME verified exactly; {len(words)} words tested, {nfix} fixed words "
          f"match d^-e exactly, {nfree} words in free orbits")
    return free_vals


# AME(4,3): uniform superposition of the [4,2,3]_3 code (a, b, a+b, a+2b)
T43 = np.zeros((3,) * 4, dtype=np.int64)
for a, b in product(range(3), repeat=2):
    T43[a, b, (a + b) % 3, (a + 2 * b) % 3] = 1
run("AME(4,3)", T43, 3, 4, True)


def graph_state(n, edges):
    T = np.zeros((2,) * n, dtype=np.int64)
    for x in product((0, 1), repeat=n):
        T[x] = (-1) ** sum(x[i] * x[j] for i, j in edges)
    return T


def cut_rank_ok(n, edges):
    adj = [[0] * n for _ in range(n)]
    for i, j in edges:
        adj[i][j] = adj[j][i] = 1
    for A in combinations(range(n), n // 2):
        Ac = [i for i in range(n) if i not in A]
        rows = [sum(adj[i][j] << k for k, j in enumerate(Ac)) for i in A]
        basis = {}                      # leading bit -> vector (F_2 elimination)
        for x in rows:
            while x:
                top = x.bit_length() - 1
                if top not in basis:
                    basis[top] = x
                    break
                x ^= basis[top]
        if len(basis) < len(A):
            return False
    return True


ring5 = [(i, (i + 1) % 5) for i in range(5)]
assert cut_rank_ok(5, ring5)
run("AME(5,2) ring graph", graph_state(5, ring5), 2, 5, True)

all_edges = list(combinations(range(6), 2))
edges6 = None
for mask in range(1, 1 << 15):
    e = [all_edges[i] for i in range(15) if mask >> i & 1]
    if cut_rank_ok(6, e):
        edges6 = e
        break
print("AME(6,2) graph found:", edges6)
fv = run("AME(6,2) graph", graph_state(6, edges6), 2, 6, False)
print("ALL AME CONTROLS PASSED")
