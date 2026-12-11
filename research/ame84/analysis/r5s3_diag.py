"""Diagnostic for r5s3: orbit counts, evaluation timings, and quick discrete PT check on (4,4), (6,4), (8,4)."""
from __future__ import annotations
import itertools, math, sys, time
import numpy as np

sys.path.insert(0, ".")
from engine.core import Problem


def prime_power(q: int):
    for p in range(2, q + 1):
        if q % p == 0:
            k, r = 0, q
            while r % p == 0:
                r //= p
                k += 1
            return (p, k) if r == 1 else None
    return None


def gf_tables(q: int):
    p, k = prime_power(q)
    digs = [[(a // p ** i) % p for i in range(k)] for a in range(q)]
    enc = lambda d: sum(c * p ** i for i, c in enumerate(d))
    add_t = [[enc([(x + y) % p for x, y in zip(digs[a], digs[b])]) for b in range(q)] for a in range(q)]
    neg = [enc([(-x) % p for x in digs[a]]) for a in range(q)]
    if k == 1:
        mul_t = [[(a * b) % p for b in range(q)] for a in range(q)]
    else:
        def pmul(a, b, f):
            prod = [0] * (2 * k - 1)
            for i in range(k):
                for j in range(k):
                    prod[i + j] = (prod[i + j] + digs[a][i] * digs[b][j]) % p
            for deg in range(2 * k - 2, k - 1, -1):
                c = prod[deg]
                if c:
                    prod[deg] = 0
                    for i in range(k):
                        prod[deg - k + i] = (prod[deg - k + i] - c * f[i]) % p
            return enc(prod[:k])
        for f in itertools.product(range(p), repeat=k):
            mt = [[pmul(a, b, f) for b in range(q)] for a in range(q)]
            if all(any(mt[a][b] == 1 for b in range(1, q)) for a in range(1, q)):
                mul_t = mt
                break
    inv = [None] + [next(b for b in range(1, q) if mul_t[a][b] == 1) for a in range(1, q)]
    return add_t, mul_t, neg, inv


def closure(gens, n):
    ident = tuple(range(n))
    seen, front = {ident}, [ident]
    while front:
        nxt = []
        for g in front:
            for h in gens:
                c = tuple(h[g[i]] for i in range(n))
                if c not in seen:
                    seen.add(c)
                    nxt.append(c)
        front = nxt
    return sorted(seen)


def build_groups(n: int):
    groups = {}
    if prime_power(n - 1):
        add_t, mul_t, neg, inv = gf_tables(n - 1)
        inf = n - 1
        sq = sorted({mul_t[a][a] for a in range(1, inf)})
        mob = lambda f: tuple(f(x) for x in range(n))
        gens = [mob(lambda x: inf if x == inf else add_t[x][1])]
        for s in sq:
            gens.append(mob(lambda x, s=s: inf if x == inf else mul_t[s][x]))
        gens.append(mob(lambda x: 0 if x == inf else (inf if x == 0 else neg[inv[x]])))
        groups[f"PSL(2,{n-1})"] = closure(gens, n)
    if prime_power(n):
        add_t, mul_t, _, _ = gf_tables(n)
        gens = [tuple(add_t[x][1] for x in range(n))]
        gens += [tuple(mul_t[a][x] for x in range(n)) for a in range(1, n)]
        groups[f"AGL(1,{n})"] = closure(gens, n)
    # Cyclic Z_n
    groups[f"Z_{n}"] = closure([tuple((i + 1) % n for i in range(n))], n)
    # Bordered cyclic Z_{n-1} fixing party 0
    if n >= 4:
        groups[f"Z_{n-1}_bord"] = closure([(0,) + tuple(1 + (i % (n - 1)) for i in range(n - 1))], n)
    # Dihedral D_n
    groups[f"D_{n}"] = closure([tuple((i + 1) % n for i in range(n)), tuple((n - 1 - i) % n for i in range(n))], n)
    groups["trivial"] = [tuple(range(n))]
    return groups


def entangling_monomials(n: int, d: int):
    """Return list of monomials; each monomial is a sorted tuple of (site, sub_idx)."""
    is_pow2 = (d & (d - 1)) == 0
    r = int(round(math.log2(d))) if is_pow2 else 1
    if is_pow2:
        vars_ = [(i, b) for i in range(n) for b in range(r)]
        mons = []
        for deg in (2, 3):
            for comb in itertools.combinations(vars_, deg):
                sites = {s for s, _ in comb}
                if len(sites) >= 2:
                    mons.append(comb)
    else:
        # Polynomial monomials of degree 2 and 3 spanning >= 2 sites (x_i x_j, x_i^2 x_j, x_i x_j x_k)
        mons = []
        for i, j in itertools.combinations(range(n), 2):
            mons.append(((i, 1), (j, 1)))
            mons.append(((i, 2), (j, 1)))
            mons.append(((i, 1), (j, 2)))
        for i, j, k in itertools.combinations(range(n), 3):
            mons.append(((i, 1), (j, 1), (k, 1)))
    return mons


def monomial_orbits(mons, group):
    mon_set = {m: idx for idx, m in enumerate(mons)}
    seen = set()
    orbits = []
    for idx, m in enumerate(mons):
        if idx in seen:
            continue
        orb = set()
        for g in group:
            m2 = tuple(sorted((g[s], b) for s, b in m))
            orb.add(mon_set[m2])
        seen.update(orb)
        orbits.append(sorted(orb))
    return orbits


def cut_orbits(problem: Problem, group):
    n = problem.n
    even = (n % 2 == 0)
    cut_map = {}
    for idx, (S, Sc) in enumerate(problem.cuts):
        key = frozenset(S)
        cut_map[key] = idx
        if even:
            cut_map[frozenset(Sc)] = idx
    seen = set()
    reps, weights = [], []
    for idx, (S, _) in enumerate(problem.cuts):
        if idx in seen:
            continue
        orb = set()
        for g in group:
            S2 = frozenset(g[i] for i in S)
            orb.add(cut_map[S2])
        seen.update(orb)
        reps.append(idx)
        weights.append(len(orb))
    return reps, weights


def main():
    for n, d in [(4, 4), (6, 4), (8, 4), (4, 3), (5, 2), (6, 2), (8, 5)]:
        P = Problem(n, d)
        mons = entangling_monomials(n, d)
        print(f"\n=== (n={n}, d={d}) N={d**n} ncuts={len(P.cuts)} entangling_mons={len(mons)} ===")
        for gname, G in build_groups(n).items():
            orbs = monomial_orbits(mons, G)
            reps, wts = cut_orbits(P, G)
            print(f"  {gname:12s} |G|={len(G):3d}  mon_orbits={len(orbs):4d}  cut_orbits={len(reps):2d} wts={wts}")

    # Timing check on (8,4) and (6,4)
    for n, d in [(6, 4), (8, 4)]:
        P = Problem(n, d)
        N = d ** n
        rng = np.random.default_rng(0)
        z = np.exp(1j * rng.uniform(0, 2 * np.pi, N)) / np.sqrt(N)
        psi = z.reshape(P.shape)
        t0 = time.perf_counter()
        reps = 5 if n == 8 else 50
        for _ in range(reps):
            e = P.cut_errors(psi)
        dt = (time.perf_counter() - t0) / reps
        print(f"\nTiming ({n},{d}) full {len(P.cuts)} cuts: {dt*1000:.2f} ms/eval (1 cut ~ {dt*1000/len(P.cuts):.2f} ms)")
        # Float32 / complex64 timing check
        psi64 = psi.astype(np.complex64)
        eye64 = np.eye(P.D, dtype=np.complex64)
        perms = [S + Sc for S, Sc in P.cuts]
        t0 = time.perf_counter()
        for _ in range(reps):
            errs = []
            for p in perms:
                M = psi64.transpose(p).reshape(P.D, -1)
                G = P.D * (M @ M.conj().T) - eye64
                errs.append(float(np.linalg.norm(G)) / math.sqrt(P.D))
        dt64 = (time.perf_counter() - t0) / reps
        print(f"Timing ({n},{d}) complex64 {len(P.cuts)} cuts: {dt64*1000:.2f} ms/eval (1 cut ~ {dt64*1000/len(P.cuts):.2f} ms)")


if __name__ == "__main__":
    main()
