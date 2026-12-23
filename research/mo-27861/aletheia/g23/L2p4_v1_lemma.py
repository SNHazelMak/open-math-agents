# Verifier v1: random-module test of the obstruction rank bounds (3) and (4) of L2p4.
# For a p-group W, a kW-module L, S=L^W, a normalized scalar 2-cocycle beta:
#   rankU := dim of image of S -> H^2(W,L), s |-> [beta*s];   claim (3): rankU <= h = dim H^1(W,L).
# Claim (4): if L < M, M/L trivial of dim 1, M^W <= L and beta = lambda o alpha for alpha in Z^2(W,M),
#   then rankU <= h-1.
import itertools, random, sys
import numpy as np

def rref_rank(A, p):
    A = np.array(A, dtype=np.int64) % p
    if A.size == 0: return 0
    r = 0; rows, cols = A.shape
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i, c]:
                piv = i; break
        if piv is None: continue
        A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        A[r] = (A[r] * inv) % p
        nz = np.nonzero(A[:, c])[0]
        for i in nz:
            if i != r:
                A[i] = (A[i] - A[i, c] * A[r]) % p
        r += 1
        if r == rows: break
    return r

def nullspace(A, p):
    A = np.array(A, dtype=np.int64) % p
    rows, cols = A.shape
    A = A.copy(); pivcols = []; r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i, c]:
                piv = i; break
        if piv is None: continue
        A[[r, piv]] = A[[piv, r]]
        A[r] = (A[r] * pow(int(A[r, c]), p - 2, p)) % p
        nz = np.nonzero(A[:, c])[0]
        for i in nz:
            if i != r:
                A[i] = (A[i] - A[i, c] * A[r]) % p
        pivcols.append(c); r += 1
        if r == rows: break
    free = [c for c in range(cols) if c not in pivcols]
    basis = []
    for f in free:
        v = np.zeros(cols, dtype=np.int64); v[f] = 1
        for i, pc in enumerate(pivcols):
            v[pc] = (-A[i, f]) % p
        basis.append(v)
    return np.array(basis, dtype=np.int64).reshape(len(basis), cols)

# ---- groups as permutation tuples ----
def closure(gens):
    n = len(gens[0]); e = tuple(range(n)); els = [e]; seen = {e}; i = 0
    while i < len(els):
        for g in gens:
            h = tuple(g[els[i][k]] for k in range(n))
            if h not in seen: seen.add(h); els.append(h)
        i += 1
    return els

def mk_group(gens):
    els = closure(gens); idx = {g: i for i, g in enumerate(els)}; n = len(els[0])
    mul = [[idx[tuple(a[b[k]] for k in range(n))] for b in els] for a in els]  # a*b = a after b
    return els, mul

def cyc(n, shift=0, total=None):
    total = total or n
    return tuple(list(range(shift)) + [shift + (i + 1) % n for i in range(n)] + list(range(shift + n, total)))

def perm_from_cycles(n, cs):
    a = list(range(n))
    for cy in cs:
        for i in range(len(cy)): a[cy[i]] = cy[(i + 1) % len(cy)]
    return tuple(a)

def groups():
    G = {}
    G['C2'] = (2, mk_group([cyc(2)]))
    G['C4'] = (2, mk_group([cyc(4)]))
    G['C8'] = (2, mk_group([cyc(8)]))
    G['C2xC2'] = (2, mk_group([cyc(2, 0, 4), cyc(2, 2, 4)]))
    G['C4xC2'] = (2, mk_group([cyc(4, 0, 6), cyc(2, 4, 6)]))
    G['C2^3'] = (2, mk_group([cyc(2, 0, 6), cyc(2, 2, 6), cyc(2, 4, 6)]))
    G['D8'] = (2, mk_group([(1, 2, 3, 0), (0, 3, 2, 1)]))
    # Q8 regular rep
    G['Q8'] = (2, mk_group([perm_from_cycles(8, [(0,1,3,6),(2,5,7,4)]), perm_from_cycles(8, [(0,2,3,7),(1,4,6,5)])]))
    G['C3'] = (3, mk_group([cyc(3)]))
    G['C9'] = (3, mk_group([cyc(9)]))
    G['C3xC3'] = (3, mk_group([cyc(3, 0, 6), cyc(3, 3, 6)]))
    G['C5'] = (5, mk_group([cyc(5)]))
    return G

class Mod:
    def __init__(self, mats, p): self.mats = mats; self.p = p; self.dim = mats[0].shape[0]

def regular(els, mul, p):
    n = len(els)
    mats = []
    for x in range(n):
        A = np.zeros((n, n), dtype=np.int64)
        for t in range(n): A[mul[x][t], t] = 1  # x . e_t = e_{xt}
        mats.append(A)
    return mats

def direct_sum(ms):
    k = len(ms[0]); out = []
    for x in range(k):
        dims = [m[x].shape[0] for m in ms]; D = sum(dims); A = np.zeros((D, D), dtype=np.int64); o = 0
        for m in ms:
            d = m[x].shape[0]; A[o:o + d, o:o + d] = m[x]; o += d
        out.append(A)
    return out

def span_closure(vecs, mats, p):
    basis = []
    def add(v):
        nonlocal basis
        cand = basis + [v]
        if rref_rank(np.array(cand), p) > len(basis): basis.append(v % p); return True
        return False
    queue = [v % p for v in vecs]
    while queue:
        v = queue.pop()
        if add(v):
            for A in mats: queue.append(A.dot(v) % p)
    return np.array(basis, dtype=np.int64)

def solve_coords(Bt, v, p):
    # Bt columns basis; solve Bt c = v
    n = Bt.shape[1]
    aug = np.concatenate([Bt, v.reshape(-1, 1)], axis=1)
    ns = nullspace(aug, p)
    for w in ns:
        if w[-1] % p:
            c = (-w[:n] * pow(int(w[-1]), p - 2, p)) % p
            return c
    raise ValueError("not in span")

def submodule(mats, basis, p):
    Bt = basis.T
    return [np.array([solve_coords(Bt, A.dot(b) % p, p) for b in basis], dtype=np.int64).T for A in mats]

def quotient(mats, sub, p):
    d = mats[0].shape[0]
    # complement basis by extending
    comp = []; cur = list(sub)
    for i in range(d):
        e = np.zeros(d, dtype=np.int64); e[i] = 1
        if rref_rank(np.array(cur + [e]), p) > len(cur): cur.append(e); comp.append(e)
    full = np.array(cur, dtype=np.int64).T
    k = len(sub)
    res = []
    for A in mats:
        cols = []
        for e in comp:
            c = solve_coords(full, A.dot(e) % p, p); cols.append(c[k:])
        res.append(np.array(cols, dtype=np.int64).T)
    return res

def fixed(mats, p):
    d = mats[0].shape[0]
    A = np.concatenate([(M - np.eye(d, dtype=np.int64)) % p for M in mats], axis=0)
    return nullspace(A, p)

def h1(mats, mul, p):
    n = len(mats); d = mats[0].shape[0]
    rows = []
    for x in range(n):
        for y in range(n):
            # f(xy) - f(x) - x f(y) = 0
            R = np.zeros((d, n * d), dtype=np.int64)
            R[:, mul[x][y] * d:(mul[x][y] + 1) * d] += np.eye(d, dtype=np.int64)
            R[:, x * d:(x + 1) * d] -= np.eye(d, dtype=np.int64)
            R[:, y * d:(y + 1) * d] -= mats[x]
            rows.append(R % p)
    z1 = n * d - rref_rank(np.concatenate(rows), p)
    r = len(fixed(mats, p))
    return z1 - (d - r)

def coboundary_matrix(mats, mul, p):
    # rows: delta of basis functions f = e_{x,i}; delta f(x,y) = f(x) + x f(y) - f(xy)
    n = len(mats); d = mats[0].shape[0]
    rows = []
    for z in range(n):
        for i in range(d):
            v = np.zeros((n, n, d), dtype=np.int64)
            e = np.zeros(d, dtype=np.int64); e[i] = 1
            for x in range(n):
                for y in range(n):
                    if x == z: v[x, y] += e
                    if y == z: v[x, y] += mats[x].dot(e)
                    if mul[x][y] == z: v[x, y] -= e
            rows.append(v.reshape(-1) % p)
    return np.array(rows)

def rank_U(mats, mul, p, beta, S):
    B2 = coboundary_matrix(mats, mul, p)
    r0 = rref_rank(B2, p)
    n = len(mats); d = mats[0].shape[0]
    extra = []
    for s in S:
        v = np.zeros((n, n, d), dtype=np.int64)
        for x in range(n):
            for y in range(n): v[x, y] = beta[x, y] * s
        extra.append(v.reshape(-1) % p)
    if not extra: return 0
    return rref_rank(np.concatenate([B2, np.array(extra)]), p) - r0

def cocycles(mats, mul, p, e):
    # normalized Z^2(W,M): x a(y,z) - a(xy,z) + a(x,yz) - a(x,y) = 0, a(e,.)=a(.,e)=0
    n = len(mats); d = mats[0].shape[0]; I = np.eye(d, dtype=np.int64)
    idx = lambda x, y: (x * n + y) * d
    rows = []
    for x in range(n):
        for y in range(n):
            for z in range(n):
                R = np.zeros((d, n * n * d), dtype=np.int64)
                R[:, idx(y, z):idx(y, z) + d] += mats[x]
                R[:, idx(mul[x][y], z):idx(mul[x][y], z) + d] -= I
                R[:, idx(x, mul[y][z]):idx(x, mul[y][z]) + d] += I
                R[:, idx(x, y):idx(x, y) + d] -= I
                rows.append(R % p)
    for x in range(n):
        for (a, b) in [(e, x), (x, e)]:
            R = np.zeros((d, n * n * d), dtype=np.int64); R[:, idx(a, b):idx(a, b) + d] = I; rows.append(R)
    return nullspace(np.concatenate(rows), p)

def rand_comb(basis, p):
    if len(basis) == 0: return None
    c = np.array([random.randrange(p) for _ in range(len(basis))])
    return (c.dot(basis)) % p

def random_module(els, mul, p, rng):
    n = len(els); reg = regular(els, mul, p)
    kind = rng.choice(['sub', 'quot', 'subquot', 'omega'])
    c = rng.choice([1, 1, 2, 2, 3]) if n <= 4 else rng.choice([1, 1, 2])
    F = direct_sum([reg] * c)
    D = F[0].shape[0]
    def rvec(): return np.array([rng.randrange(p) for _ in range(D)], dtype=np.int64)
    if kind == 'omega':
        # Omega^k(k) via augmentation kernels, k = 1 or 2, or its dual-ish quotient
        aug = np.ones((1, n), dtype=np.int64)
        K = nullspace(aug, p)
        mats = submodule(reg, K, p)
        if rng.random() < 0.5:
            # Omega^2: kernel of free cover of Omega^1
            g = K  # generators of Omega^1 as module: take projective cover F^m -> K
            gens_needed = []
            cur = np.zeros((0, len(K)), dtype=np.int64)
            for v in np.eye(len(K), dtype=np.int64):
                cl = span_closure(list(cur) + [v], mats, p) if len(cur) else span_closure([v], mats, p)
                if len(cl) > len(cur): gens_needed.append(v); cur = cl
                if len(cur) == len(K): break
            m = len(gens_needed); Fm = direct_sum([reg] * m)
            # map F^m -> Omega^1: e_{j,t} -> t . g_j
            cols = []
            for j, gv in enumerate(gens_needed):
                for t in range(n): cols.append(mats[t].dot(gv) % p)
            Phi = np.array(cols, dtype=np.int64).T
            ker = nullspace(Phi, p)
            mats = submodule(Fm, ker, p)
        return mats
    gens = [rvec() for _ in range(rng.choice([1, 1, 2, 3]))]
    sub = span_closure(gens, F, p)
    if len(sub) == 0: return None
    if kind == 'sub': return submodule(F, sub, p)
    if kind == 'quot':
        if len(sub) == D: return None
        return quotient(F, list(sub), p)
    # subquotient
    Sm = submodule(F, sub, p)
    d2 = Sm[0].shape[0]
    g2 = [np.array([rng.randrange(p) for _ in range(d2)], dtype=np.int64)]
    sub2 = span_closure(g2, Sm, p)
    if len(sub2) == 0 or len(sub2) == d2: return Sm
    return quotient(Sm, list(sub2), p)

def run(trials_per, seed=1):
    rng = random.Random(seed); random.seed(seed)
    hist = {}; hist3 = {}; tot = 0; tight3 = 0; tests4 = 0; tight4 = 0; viol_scalar = 0
    for name, (p, (els, mul)) in groups().items():
        n = len(els); e = 0
        triv = [np.eye(1, dtype=np.int64)] * n
        Zk = cocycles(triv, mul, p, e)
        for t in range(trials_per):
            mats = random_module(els, mul, p, rng)
            if mats is None or mats[0].shape[0] == 0 or mats[0].shape[0] > 10: continue
            S = fixed(mats, p); h = h1(mats, mul, p)
            beta = rand_comb(Zk, p)
            if beta is None: continue
            beta = beta.reshape(n, n)
            ru = rank_U(mats, mul, p, beta, S)
            tot += 1; hist3[(h, ru)] = hist3.get((h, ru), 0) + 1
            if ru > h:
                print("VIOLATION (3)", name, "dim", mats[0].shape[0], "r", len(S), "h", h, "rankU", ru); sys.exit(1)
            if ru == h and h > 0: tight3 += 1
            # test (4): M = mats with an invariant hyperplane L containing M^W
            d = mats[0].shape[0]
            # invariant functionals: lambda with lambda o x = lambda
            A = np.concatenate([((M - np.eye(d, dtype=np.int64)) % p) for M in mats], axis=1)  # lambda row: lambda (M - I) = 0
            lam_sp = nullspace(A.T, p)
            Ssp = S
            good = [l for l in lam_sp] if len(lam_sp) else []
            if not good or d > 7: continue
            lam = rand_comb(np.array(good), p)
            if lam is None or not lam.any(): continue
            if len(Ssp) and (Ssp.dot(lam) % p).any(): continue  # need M^W <= L = ker lambda
            Lb = nullspace(lam.reshape(1, -1), p)
            Lm = submodule(mats, Lb, p)
            Zm = cocycles(mats, mul, p, e)
            alpha = rand_comb(Zm, p)
            if alpha is None: continue
            alpha = alpha.reshape(n, n, d)
            beta4 = (alpha.dot(lam)) % p
            SL = fixed(Lm, p); hL = h1(Lm, mul, p)
            ru4 = rank_U(Lm, mul, p, beta4, SL)
            tests4 += 1
            hist[(hL, ru4)] = hist.get((hL, ru4), 0) + 1
            if ru4 > hL - 1:
                print("VIOLATION (4)", name, "dimM", d, "r", len(SL), "h", hL, "rankU", ru4); sys.exit(1)
            if ru4 == hL - 1 and ru4 > 0: tight4 += 1
            # discrimination: arbitrary scalar beta on the same L can reach h
            for _ in range(3):
                bz = rand_comb(Zk, p).reshape(n, n)
                if rank_U(Lm, mul, p, bz, SL) > hL - 1: viol_scalar += 1; break
        print(name, "tests", tot, "tight(3)", tight3, "tests(4)", tests4, "tight(4)", tight4, "scalar beta exceeding h-1", viol_scalar, flush=True)
    print("hist (h,rankU) for (3):", sorted(hist3.items())); print("hist (h,rankU) for (4):", sorted(hist.items())); print("LEMMA TEST PASS")

if __name__ == '__main__':
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 30)


