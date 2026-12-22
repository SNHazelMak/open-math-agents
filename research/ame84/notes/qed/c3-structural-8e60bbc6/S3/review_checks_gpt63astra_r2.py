"""Independent checks for the review of S3/proof_gpt63astra_r2.md.

Exact checks use integers / Fractions. The unitary-completion test in
check_block_lemma is NUMERICAL (it only tries to falsify the block lemma).
"""
from fractions import Fraction as Fr
from itertools import combinations, permutations
import numpy as np

pi = {0: 4, 4: 2, 2: 6, 6: 0, 1: 3, 3: 7, 7: 5, 5: 1}
A = [0, 4, 2, 6]
B = [1, 3, 7, 5]
ok_all = True


def report(name, ok):
    global ok_all
    ok_all &= bool(ok)
    print(("PASS " if ok else "FAIL ") + name)


def pw(p, r):
    def f(s):
        for _ in range(r):
            s = p[s]
        return s
    return f


# ---------- exact: T^r signs as signed permutations on the 8 sites ----------
# T = D0 D1 P_pi with gate at destination. Action on a basis word w (digits):
# (T psi)(w) = sign(w) psi(pi^{-1} w), sign(w) = (-1)^{h_0(w)+h_1(w)}.
def apply_T(psi_dict):
    out = {}
    for w, a in psi_dict.items():
        nw = [None] * 8
        for s in range(8):
            nw[pi[s]] = w[s]
        sgn = (-1) ** ((nw[0] >> 1) + (nw[1] >> 1))
        out[tuple(nw)] = out.get(tuple(nw), 0) + sgn * a
    return out


rng = np.random.default_rng(1)
ok = True
for _ in range(200):
    w = tuple(int(x) for x in rng.integers(0, 4, 8))
    d = {w: 1}
    for _ in range(4):
        d = apply_T(d)
    h = sum(x >> 1 for x in w)
    ok &= d == {w: (-1) ** h}
    for _ in range(4):
        d = apply_T(d)
    ok &= d == {w: 1}
report("T^4 = D^{x8}, T^8 = I on 200 random words", ok)

# T^2 sign on words whose high string is constant on cycles or alternating
def T2_sign(w):
    d = apply_T(apply_T({w: 1}))
    (nw, s), = d.items()
    return nw, s

ok = True
for hA in (0, 1):
    for hB in (0, 1):
        for alt in (False, True):
            h = [0] * 8
            for j, s in enumerate(A):
                h[s] = (hA + (j if alt else 0)) % 2
            for j, s in enumerate(B):
                h[s] = (hB + (j if alt else 0)) % 2
            for _ in range(20):
                l = rng.integers(0, 2, 8)
                w = tuple(int(2 * h[s] + l[s]) for s in range(8))
                nw, s = T2_sign(w)
                ok &= s == 1
report("T^2 sign is +1 on fibers constant or alternating on both cycles", ok)

# pi^2 transpositions and pairing
pi2 = pw(pi, 2)
report("pi^2 = (0 2)(4 6)(1 7)(3 5)",
       all(pi2(a) == b and pi2(b) == a for a, b in [(0, 2), (4, 6), (1, 7), (3, 5)]))

# orbit of {0,1} and {0,3} edges -> connected 8-cycle
edges = set()
for e in ({0, 1}, {0, 3}):
    cur = e
    for _ in range(4):
        edges.add(frozenset(cur))
        cur = {pi[x] for x in cur}
adj = {s: set() for s in range(8)}
for e in edges:
    a, b = tuple(e)
    adj[a].add(b); adj[b].add(a)
seen, st = {0}, [0]
while st:
    x = st.pop()
    for y in adj[x]:
        if y not in seen:
            seen.add(y); st.append(y)
report("orbits of {0,1},{0,3}: 8 edges, 2-regular, connected",
       len(edges) == 8 and all(len(v) == 2 for v in adj.values()) and len(seen) == 8)

# Phi (move B ports forward, toggle at endpoints arriving at 1) is the inverse of
# the B-half of a one-step turn, and commutes with all turns (signed port maps).
def compose(p2, p1):  # first p1 then p2; elements (perm dict, toggle dict on source)
    perm = {s: p2[0][p1[0][s]] for s in range(8)}
    tog = {s: (p1[1][s] + p2[1][p1[0][s]]) % 2 for s in range(8)}
    return perm, tog

pinv = {v: k for k, v in pi.items()}
turn1 = ({s: pinv[s] for s in range(8)}, {s: int(s in (0, 1)) for s in range(8)})
phi = ({s: (pi[s] if s in B else s) for s in range(8)},
       {s: int(s in B and pi[s] == 1) for s in range(8)})
ok = True
cur = ({s: s for s in range(8)}, {s: 0 for s in range(8)})
for r in range(9):
    ok &= compose(phi, cur) == compose(cur, phi)
    cur = compose(turn1, cur)
bhalf = ({s: (pinv[s] if s in B else s) for s in range(8)}, {s: int(s == 1) for s in range(8)})
ident = ({s: s for s in range(8)}, {s: 0 for s in range(8)})
ok &= compose(phi, bhalf) == ident and compose(bhalf, phi) == ident
ok &= phi[0][1] == 3 and phi[0][0] == 0
report("Phi commutes with every turn, inverts the B-half turn, sends port 1->3 fixing 0", ok)

# ---------- exact: individual mass cap 7/2560 ----------
def ff(n, k):
    r = 1
    for i in range(k):
        r *= n - i
    return r

ok = all(Fr(N * (N - 1) * (N - 3) * (N - 4), 1120) >= (1 if N == 8 else 0) for N in range(9))
ok &= all(N * (N - 1) * (N - 3) * (N - 4) == ff(N, 4) - 2 * ff(N, 3) + 2 * ff(N, 2) for N in range(20))
E = Fr(ff(8, 4), 4 ** 4) - 2 * Fr(ff(8, 3), 4 ** 3) + 2 * Fr(ff(8, 2), 4 ** 2)
ok &= E / 1120 == Fr(7, 2560) and 256 * Fr(7, 2560) == Fr(7, 10)
report("majorant, falling-factorial identity, cap 7/2560 -> p_w <= 7/10", ok)

# ---------- exact: §5.1 parity of heavy indices, k even ----------
ok = True
for S in combinations(range(8), 4):
    Sc = [s for s in range(8) if s not in S]
    for h0 in (0, 1):
        h = [0] * 8
        for j, s in enumerate(A):
            h[s] = (h0 + j) % 2
        for j, s in enumerate(B):
            h[s] = (h0 + j) % 2
        hb = [1 - x for x in h]
        k = [h[s] if s in S else hb[s] for s in range(8)]
        ok &= sum(k) % 2 == 0 and k != h and k != hb
        ok &= sum(h[s] for s in S) % 2 == sum(hb[s] for s in S) % 2
report("alternating h: crossed fiber k even and ordinary; h|S, hbar|S same parity", ok)

ok = True
for choice in range(16):
    S = [(0, 2), (4, 6), (1, 7), (3, 5)]
    S = [p[(choice >> i) & 1] for i, p in enumerate(S)]
    for h0 in (0, 1):
        h = [0] * 8
        for j, s in enumerate(A):
            h[s] = (h0 + j) % 2
        for j, s in enumerate(B):
            h[s] = (h0 + j) % 2
        ok &= sum(h[s] for s in S) == 2
report("transversal of pi^2 transpositions: alternating h has weight 2 there", ok)

# ---------- exact: 15 < 70 masks; greedy projection lemma brute force ----------
report("C(6,2)=15 < C(8,4)=70", 15 < 70)
ok = True
for _ in range(300):
    words = set()
    while len(words) < 8:
        words.add(tuple(int(x) for x in rng.integers(0, 2, 8)))
    words = list(words)
    best = max(len({tuple(w[s] for s in S) for w in words}) for S in combinations(range(8), 4))
    ok &= best >= 5
report("8 distinct binary words always have >=5 projections on some 4-set (300 random)", ok)

# ---------- block lemma: exhaustive support patterns + NUMERICAL realizability ----------
def popc(x):
    return bin(x).count("1")


def patterns(n, fmax):
    masks = [m for m in range(1, 1 << n) if popc(m) >= 2]
    res = []

    def rec(rows, start, tot):
        if len(rows) == n:
            if tot <= 2 * n:
                return
            cols = [sum(((r >> j) & 1) << i for i, r in enumerate(rows)) for j in range(n)]
            if any(popc(c) < 2 for c in cols):
                return
            if any(popc(a & b) == 1 for a, b in combinations(cols, 2)):
                return
            # connectivity of bipartite graph
            seenr, seenc, st = {0}, set(), [("r", 0)]
            while st:
                t, i = st.pop()
                if t == "r":
                    for j in range(n):
                        if (rows[i] >> j) & 1 and j not in seenc:
                            seenc.add(j); st.append(("c", j))
                else:
                    for i2 in range(n):
                        if (rows[i2] >> i) & 1 and i2 not in seenr:
                            seenr.add(i2); st.append(("r", i2))
            if len(seenr) == n and len(seenc) == n:
                res.append(tuple(rows))
            return
        for idx in range(start, len(masks)):
            m = masks[idx]
            nt = tot + popc(m)
            if nt + 2 * (n - len(rows) - 1) > 2 * n + fmax:
                continue
            if any(popc(m & r) == 1 for r in rows):
                continue
            rec(rows + [m], idx, nt)

    rec([], 0, 0)
    return res


def canon(rows, n):
    best = None
    for p in permutations(range(n)):
        rr = sorted(sum(((r >> p[j]) & 1) << j for j in range(n)) for r in rows)
        t = tuple(rr)
        if best is None or t < best:
            best = t
    return best


def try_unitary(rows, n, tries=12, iters=3000):
    from scipy.optimize import minimize
    mask = np.array([[(rows[i] >> j) & 1 for j in range(n)] for i in range(n)], bool)
    k = mask.sum()
    best = (np.inf, 0.0)
    for t in range(tries):
        x0 = rng.normal(size=2 * k)

        def f(x):
            M = np.zeros((n, n), complex)
            M[mask] = x[:k] + 1j * x[k:]
            G = M.conj().T @ M - np.eye(n)
            return float(np.sum(np.abs(G) ** 2))
        r = minimize(f, x0, method="BFGS", options={"maxiter": iters, "gtol": 1e-12})
        M = np.zeros((n, n), complex)
        M[mask] = r.x[:k] + 1j * r.x[k:]
        mn = np.abs(M[mask]).min()
        if r.fun < 1e-14 and mn > 1e-3:
            return (r.fun, mn)
        if r.fun < best[0]:
            best = (r.fun, mn)
    return best


print("Block lemma: connected supports, min degree >= 2, no single-overlap, excess 1..4")
summary_ok = True
for n in range(3, 8):
    pats = patterns(n, 4)
    cl = {}
    for p in pats:
        cl.setdefault(canon(p, n), p)
    for c in sorted(cl, key=lambda c: (sum(popc(r) for r in c), c)):
        f = sum(popc(r) for r in c) - 2 * n
        res = try_unitary(c, n)
        real = res[0] < 1e-14 and res[1] > 1e-3
        degr = [popc(r) for r in c]
        degc = [sum((r >> j) & 1 for r in c) for j in range(n)]
        R = sum(d > 2 for d in degr); C = sum(d > 2 for d in degc)
        allowed = (n == 3 and f in (2, 3)) or (n == 4 and f == 4 and R + C >= 6 and (R + C > 6 or {R, C} == {2, 4}))
        if real and not allowed:
            summary_ok = False
        print(f"  n={n} f={f} R={R} C={C} realizable(NUMERICAL)={real} loss={res[0]:.2e} minabs={res[1]:.3f} allowed_by_lemma={allowed}")
    print(f"  n={n}: {len(cl)} classes")
report("NUMERICAL: every realizable small-excess support is one allowed by the block lemma", summary_ok)

print("ALL PASS" if ok_all else "SOME FAIL")
