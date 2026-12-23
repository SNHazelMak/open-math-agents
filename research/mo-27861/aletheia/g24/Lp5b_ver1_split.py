"""Lp5b verifier 1: independent brute-force test of the Splitting Lemma (Lp5b §1)
and of the L2p4 consequence rank U_beta = h  =>  j = h.

For a finite p-group V, a kV-module L (S = L^V, r = dim S), h = dim H^1(V,L),
j = dim H^2(V,L) and a scalar 2-cocycle beta, U_beta : S -> H^2(V,L), s -> [beta s].
Claim: if rank U_beta = h and H <= V is cyclic of order p with [beta]|_H = 0,
then L is free on restriction to H.  Also checks j = h on equality.
Mutant (should FAIL somewhere): drop the hypothesis [beta]|_H = 0.
Everything is computed from cochains; no code is shared with the author.
"""
import itertools, random, sys
import numpy as np

random.seed(20261223)

def rank_mod(A, p):
    A = np.array(A, dtype=np.int64) % p
    if A.size == 0:
        return 0
    A = A.copy()
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        if r == rows:
            break
        piv = np.nonzero(A[r:, c])[0]
        if piv.size == 0:
            continue
        i = r + piv[0]
        if i != r:
            A[[r, i]] = A[[i, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        A[r] = (A[r] * inv) % p
        nz = np.nonzero(A[:, c])[0]
        nz = nz[nz != r]
        if nz.size:
            A[nz] = (A[nz] - np.outer(A[nz, c], A[r])) % p
        r += 1
    return r

def nullspace_mod(A, p):
    """basis of {x : A x = 0} over GF(p); A is m x n"""
    A = np.array(A, dtype=np.int64) % p
    m, n = A.shape
    A = A.copy()
    pivcols = []
    r = 0
    for c in range(n):
        if r == m:
            break
        piv = np.nonzero(A[r:, c])[0]
        if piv.size == 0:
            continue
        i = r + piv[0]
        if i != r:
            A[[r, i]] = A[[i, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        A[r] = (A[r] * inv) % p
        nz = np.nonzero(A[:, c])[0]
        nz = nz[nz != r]
        if nz.size:
            A[nz] = (A[nz] - np.outer(A[nz, c], A[r])) % p
        pivcols.append(c)
        r += 1
    free = [c for c in range(n) if c not in pivcols]
    basis = []
    for f in free:
        x = np.zeros(n, dtype=np.int64)
        x[f] = 1
        for k, pc in enumerate(pivcols):
            x[pc] = (-A[k, f]) % p
        basis.append(x)
    return basis

# ---------- groups as permutation groups ----------
def compose(a, b):  # (a*b)(x) = a(b(x))
    return tuple(a[x] for x in b)

def gen_group(gens, deg):
    e = tuple(range(deg))
    els = [e]
    seen = {e}
    frontier = [e]
    while frontier:
        nf = []
        for g in frontier:
            for s in gens:
                h = compose(s, g)
                if h not in seen:
                    seen.add(h); els.append(h); nf.append(h)
        frontier = nf
    return els

def perm(cycles, deg):
    a = list(range(deg))
    for cyc in cycles:
        for i in range(len(cyc)):
            a[cyc[i]] = cyc[(i + 1) % len(cyc)]
    return tuple(a)

def make_group(name):
    if name == 'C4':   return 2, gen_group([perm([(0,1,2,3)],4)],4)
    if name == 'C8':   return 2, gen_group([perm([(0,1,2,3,4,5,6,7)],8)],8)
    if name == 'C2^2': return 2, gen_group([perm([(0,1)],4), perm([(2,3)],4)],4)
    if name == 'C2^3': return 2, gen_group([perm([(0,1)],6), perm([(2,3)],6), perm([(4,5)],6)],6)
    if name == 'C2xC4':return 2, gen_group([perm([(0,1)],6), perm([(2,3,4,5)],6)],6)
    if name == 'D8':   return 2, gen_group([perm([(0,1,2,3)],4), perm([(0,2)],4)],4)
    if name == 'Q8':
        # regular rep of Q8 on {+-1,+-i,+-j,+-k}
        units = ['1','i','j','k']
        tab = {('1',u):(1,u) for u in units}
        tab.update({(u,'1'):(1,u) for u in units})
        tab.update({('i','i'):(-1,'1'),('j','j'):(-1,'1'),('k','k'):(-1,'1'),
                    ('i','j'):(1,'k'),('j','k'):(1,'i'),('k','i'):(1,'j'),
                    ('j','i'):(-1,'k'),('k','j'):(-1,'i'),('i','k'):(-1,'j')})
        pts = [(s,u) for s in (1,-1) for u in units]
        idx = {q:n for n,q in enumerate(pts)}
        def lm(q):
            s0,u0 = q
            return tuple(idx[(s0*s1*tab[(u0,u1)][0], tab[(u0,u1)][1])] for (s1,u1) in pts)
        return 2, gen_group([lm((1,'i')), lm((1,'j'))], 8)
    if name == 'C3^2': return 3, gen_group([perm([(0,1,2)],6), perm([(3,4,5)],6)],6)
    if name == 'C9':   return 3, gen_group([perm([(0,1,2,3,4,5,6,7,8)],9)],9)
    raise ValueError(name)

class Grp:
    def __init__(self, name):
        self.p, els = make_group(name)
        self.name = name
        self.els = els
        self.n = len(els)
        self.idx = {g:i for i,g in enumerate(els)}
        self.mul = [[self.idx[compose(a,b)] for b in els] for a in els]
        self.e = self.idx[tuple(range(len(els[0])))]
        self.order = []
        for i in range(self.n):
            k, x = 1, i
            while x != self.e:
                x = self.mul[x][i]; k += 1
            self.order.append(k)

# ---------- modules: list of matrices rho[g] (n x n), left action ----------
def regular(G, p, sub=None):
    # permutation module k[G/sub] (left cosets g*sub); sub = list of indices
    if sub is None: sub = [G.e]
    cosets = []
    seen = set()
    for g in range(G.n):
        c = frozenset(G.mul[g][h] for h in sub)
        if c not in seen:
            seen.add(c); cosets.append(c)
    ci = {c:i for i,c in enumerate(cosets)}
    m = len(cosets)
    rho = []
    for g in range(G.n):
        R = np.zeros((m, m), dtype=np.int64)
        for i, c in enumerate(cosets):
            gc = frozenset(G.mul[g][x] for x in c)
            R[ci[gc], i] = 1
        rho.append(R)
    return rho

def dsum(r1, r2):
    out = []
    for A, B in zip(r1, r2):
        n1, n2 = A.shape[0], B.shape[0]
        R = np.zeros((n1+n2, n1+n2), dtype=np.int64)
        R[:n1,:n1] = A; R[n1:,n1:] = B
        out.append(R)
    return out

def row_basis(vecs, p):
    """echelon basis of span of vecs"""
    if not vecs: return []
    A = np.array(vecs, dtype=np.int64) % p
    basis = []
    A = A.copy(); rows, cols = A.shape; r = 0
    for c in range(cols):
        if r == rows: break
        piv = np.nonzero(A[r:, c])[0]
        if piv.size == 0: continue
        i = r + piv[0]
        if i != r: A[[r,i]] = A[[i,r]]
        A[r] = (A[r] * pow(int(A[r,c]), p-2, p)) % p
        nz = np.nonzero(A[:, c])[0]; nz = nz[nz != r]
        if nz.size: A[nz] = (A[nz] - np.outer(A[nz,c], A[r])) % p
        r += 1
    return [A[i] for i in range(r)]

def submodule(rho, gens, p):
    vecs = []
    for v in gens:
        for R in rho:
            vecs.append((R @ v) % p)
    B = row_basis(vecs, p)
    return B

def solve_coords(B, w, p):
    # coordinates of w in basis B (rows); assumes w in span
    k = len(B)
    A = np.array(B, dtype=np.int64).T % p   # n x k
    aug = np.concatenate([A, (np.array(w)%p).reshape(-1,1)], axis=1)
    ns = nullspace_mod(aug, p)
    for x in ns:
        if x[-1] % p:
            c = (-x[:-1] * pow(int(x[-1]), p-2, p)) % p
            return c
    raise RuntimeError('not in span')

def restrict(rho, B, p):
    out = []
    for R in rho:
        cols = [solve_coords(B, (R @ b) % p, p) for b in B]
        out.append(np.array(cols, dtype=np.int64).T % p)
    return out

def quotient(rho, B, p):
    n = rho[0].shape[0]
    # extend B to full basis by standard vectors
    full = list(B); rk = len(B)
    comp = []
    for i in range(n):
        e = np.zeros(n, dtype=np.int64); e[i] = 1
        if rank_mod(full + [e], p) > rk:
            full.append(e); comp.append(e); rk += 1
    out = []
    k = len(B)
    for R in rho:
        cols = []
        for c in comp:
            co = solve_coords(full, (R @ c) % p, p)
            cols.append(co[k:])
        out.append(np.array(cols, dtype=np.int64).T % p if cols else np.zeros((0,0),dtype=np.int64))
    return out

# ---------- cohomology ----------
def cochain_maps(G, rho, p):
    n = rho[0].shape[0]; N = G.n
    I = np.eye(n, dtype=np.int64)
    # d0: L -> C^1, (d0 l)(g) = g l - l
    d0 = np.zeros((N*n, n), dtype=np.int64)
    for g in range(N):
        d0[g*n:(g+1)*n, :] = rho[g] - I
    # d1: C^1 -> C^2, (d1 f)(x,y) = f(x) + x f(y) - f(xy)
    d1 = np.zeros((N*N*n, N*n), dtype=np.int64)
    for x in range(N):
        for y in range(N):
            r0 = (x*N + y)*n
            d1[r0:r0+n, x*n:(x+1)*n] += I
            d1[r0:r0+n, y*n:(y+1)*n] += rho[x]
            xy = G.mul[x][y]
            d1[r0:r0+n, xy*n:(xy+1)*n] -= I
    return d0 % p, d1 % p

def d2_map(G, rho, p):
    n = rho[0].shape[0]; N = G.n
    I = np.eye(n, dtype=np.int64)
    d2 = np.zeros((N**3*n, N*N*n), dtype=np.int64)
    for x in range(N):
        for y in range(N):
            for z in range(N):
                r0 = ((x*N+y)*N+z)*n
                def blk(a,b): return (a*N+b)*n
                c = blk(y,z); d2[r0:r0+n, c:c+n] += rho[x]
                c = blk(G.mul[x][y], z); d2[r0:r0+n, c:c+n] -= I
                c = blk(x, G.mul[y][z]); d2[r0:r0+n, c:c+n] += I
                c = blk(x, y); d2[r0:r0+n, c:c+n] -= I
    return d2 % p

def scalar_classes(G, p):
    triv = [np.eye(1, dtype=np.int64) for _ in range(G.n)]
    d0, d1 = cochain_maps(G, triv, p)
    d2 = d2_map(G, triv, p)
    Z2 = nullspace_mod(d2, p)
    B2 = [d1[:, i] for i in range(d1.shape[1])]
    B2b = row_basis(B2, p)
    rb = len(B2b)
    reps = []
    cur = list(B2b)
    for z in Z2:
        if rank_mod(cur + [z], p) > len(cur):
            cur.append(z); reps.append(z)
    # all classes: linear combinations of reps
    classes = []
    for coeffs in itertools.product(range(p), repeat=len(reps)):
        v = np.zeros(G.n*G.n, dtype=np.int64)
        for c, z in zip(coeffs, reps):
            v = (v + c*z) % p
        classes.append(v)
    return classes

def cyclic_p_subgroups(G):
    p = G.p
    subs = set()
    for g in range(G.n):
        if G.order[g] == p:
            H = [G.e]; x = g
            while x != G.e:
                H.append(x); x = G.mul[x][g]
            subs.add((frozenset(H), min(h for h in H if h != G.e)))
    out = []
    seen = set()
    for H, g in subs:
        if H not in seen:
            seen.add(H); out.append((sorted(H), g))
    return out

def beta_trivial_on(G, beta, H, p):
    # is beta restricted to H x H a coboundary on H?  solve gamma: H -> k with
    # beta(x,y) = gamma(x) + gamma(y) - gamma(xy)
    Hl = list(H); hi = {h:i for i,h in enumerate(Hl)}; m = len(Hl)
    rows = []; rhs = []
    for x in Hl:
        for y in Hl:
            row = np.zeros(m, dtype=np.int64)
            row[hi[x]] += 1; row[hi[y]] += 1; row[hi[G.mul[x][y]]] -= 1
            rows.append(row % p); rhs.append(beta[x*G.n + y] % p)
    A = np.array(rows); b = np.array(rhs)
    return rank_mod(A, p) == rank_mod(np.concatenate([A, b.reshape(-1,1)], axis=1), p)

def analyse(G, rho, classes, cps, want_j, stats):
    p = G.p
    n = rho[0].shape[0]
    if n == 0: return
    N = G.n
    I = np.eye(n, dtype=np.int64)
    # fixed space S
    Afix = np.concatenate([R - I for R in rho], axis=0) % p
    Sb = nullspace_mod(Afix, p); r = len(Sb)
    d0, d1 = cochain_maps(G, rho, p)
    rk_d0 = rank_mod(d0, p); rk_d1 = rank_mod(d1, p)
    z1 = N*n - rk_d1; b1 = rk_d0
    h = z1 - b1
    j = None
    if want_j:
        d2 = d2_map(G, rho, p)
        j = (N*N*n - rank_mod(d2, p)) - rk_d1
    B2cols = d1.T  # rows span B^2
    for beta in classes:
        vecs = []
        for s in Sb:
            v = np.zeros(N*N*n, dtype=np.int64)
            for idx in range(N*N):
                if beta[idx] % p:
                    v[idx*n:(idx+1)*n] = (beta[idx]*s) % p
            vecs.append(v)
        rkU = rank_mod(np.concatenate([B2cols] + ([np.array(vecs)] if vecs else []), axis=0), p) - rk_d1
        if rkU > h:
            print('VIOLATION rank U > h', G.name, n, r, h, rkU); stats['fail'] += 1
        if rkU != h:
            stats['offeq'] += 1
            continue
        stats['eq'] += 1
        if want_j:
            stats['jchecked'] += 1
            if j != h:
                print('VIOLATION j != h', G.name, n, r, h, j); stats['fail'] += 1
        for H, g in cps:
            free = (p * rank_mod(np.linalg.matrix_power(rho[g] - I, p-1) % p, p) == n)
            if beta_trivial_on(G, beta, H, p):
                stats['tested'] += 1
                if not free:
                    print('VIOLATION not free', G.name, 'n', n, 'r', r, 'h', h, 'H', H)
                    stats['fail'] += 1
            else:
                if not free:
                    stats['mutant_fail'] += 1

def random_modules(G, count, maxdim):
    p = G.p
    subgroups = [[G.e], list(range(G.n))] + [H for H, g in cyclic_p_subgroups(G)]
    bases = [regular(G, p, H) for H in subgroups]
    out = []
    tries = 0
    while len(out) < count and tries < 20*count:
        tries += 1
        b1 = random.choice(bases)
        X = b1 if random.random() < 0.4 else dsum(b1, random.choice(bases))
        dim = X[0].shape[0]
        ng = random.choice([1, 1, 2])
        gens = [np.array([random.randrange(p) for _ in range(dim)], dtype=np.int64) for _ in range(ng)]
        B = submodule(X, gens, p)
        if not B: continue
        for M in ([restrict(X, B, p)] if random.random() < 0.5 else []) + [quotient(X, B, p)] + ([X] if random.random()<0.1 else []):
            if M and M[0].shape[0] and M[0].shape[0] <= maxdim:
                out.append(M)
    return out

def main():
    plan = [('C2^2', 60, 8, True), ('C4', 40, 8, True), ('C2^3', 40, 7, False), ('C2xC4', 40, 7, False),
            ('D8', 40, 7, False), ('Q8', 30, 7, False), ('C8', 20, 8, False), ('C3^2', 40, 7, True), ('C9', 20, 7, False)]
    if len(sys.argv) > 1:
        plan = [x for x in plan if x[0] in sys.argv[1:]]
    tot = {'eq':0,'offeq':0,'tested':0,'fail':0,'mutant_fail':0,'jchecked':0}
    for name, cnt, maxdim, want_j in plan:
        G = Grp(name)
        classes = scalar_classes(G, G.p)
        cps = cyclic_p_subgroups(G)
        mods = random_modules(G, cnt, maxdim)
        stats = {'eq':0,'offeq':0,'tested':0,'fail':0,'mutant_fail':0,'jchecked':0}
        for rho in mods:
            analyse(G, rho, classes, cps, want_j and rho[0].shape[0] <= 6, stats)
        print(name, '|V|=', G.n, 'H^2 classes', len(classes), 'modules', len(mods), stats, flush=True)
        for k in tot: tot[k] += stats[k]
    print('TOTAL', tot)
    print('RESULT', 'PASS' if tot['fail'] == 0 else 'FAIL')

if __name__ == '__main__':
    main()

