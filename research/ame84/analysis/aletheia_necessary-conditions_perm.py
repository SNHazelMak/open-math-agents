"""Aletheia necessary-conditions, part 1: party-permutation symmetries of AME(2m, d) states.

Theorem 1 (draft_1.md): if P_pi psi = chi psi (trivial local action) and pi(S) = S for an m-subset S,
then chi = 1 and pi|_S, pi|_{S^c} have the same cycle type.  This script
  (A) checks the spectral fact used in the proof: for sigma, tau in S_k, spec P_d(sigma) == c * spec P_d(tau)
      for a unimodular c  <=>  c = 1 and sigma ~ tau  (exhaustive for k = 4, d = 4; multiplicities computed exactly
      from orbits of computational words -- draft_2 fix of review_1 issue 7),
  (B) classifies all 22 cycle types of S_8 (admissible = passes the cut test for pi and all its powers),
  (C) tests named permutation groups on 8 points (closure + witness), with invariant-subspace dimensions,
  (D) NUMERICALLY sanity-checks the theorem on explicit AME(4,3), AME(4,4), AME(6,2) states (all symmetries found are admissible),
  (E) checks the global-twist version (V^{(x)8} P_pi) spectral criterion against brute force on small cases.
Run: py analysis\\aletheia_necessary-conditions_perm.py  (output saved next to it as .out)
"""
from __future__ import annotations

import itertools
import math
from collections import Counter
from fractions import Fraction

import numpy as np


# ----------------------------------------------------------------------------- permutation helpers
def compose(p, q):  # (p o q)(i) = p[q[i]]
    return tuple(p[q[i]] for i in range(len(q)))


def cycles(p, pts=None):
    pts = list(range(len(p))) if pts is None else list(pts)
    seen, out = set(), []
    for s in pts:
        if s in seen:
            continue
        c, x = [], s
        while x not in seen:
            seen.add(x)
            c.append(x)
            x = p[x]
        out.append(tuple(c))
    return out


def ctype(p, pts=None):
    return tuple(sorted(len(c) for c in cycles(p, pts)))


def power(p, s):
    r = tuple(range(len(p)))
    for _ in range(s):
        r = compose(p, r)
    return r


def order(p):
    return math.lcm(*[len(c) for c in cycles(p)])


def closure(gens, n):
    e = tuple(range(n))
    G, frontier = {e}, [e]
    while frontier:
        new = []
        for g in frontier:
            for h in gens:
                k = compose(h, g)
                if k not in G:
                    G.add(k)
                    new.append(k)
        frontier = new
    return G


def perm_from_cycles(cyc, n):
    p = list(range(n))
    for c in cyc:
        for i in range(len(c)):
            p[c[i]] = c[(i + 1) % len(c)]
    return tuple(p)


# ----------------------------------------------------------------------------- (A) spectra of P_d(sigma)
def spectrum_mult(sig, d):
    """Exact eigenvalue multiplicities of the tensor-factor permutation operator P_d(sig) on (C^d)^{(x)k}.
    Exact (integer/Fraction arithmetic only): P_d(sig) permutes the computational words; on the span of a
    <sig>-orbit of words of length l it is an l-cycle, with eigenvalues exp(2 pi i j / l), j = 0..l-1, each once.
    Returned as a dict {Fraction(j, l) mod 1: multiplicity}."""
    k = len(sig)
    seen = set()
    mult = Counter()
    for w in itertools.product(range(d), repeat=k):
        if w in seen:
            continue
        orbit, x = [], w
        while x not in seen:
            seen.add(x)
            orbit.append(x)
            y = [0] * k
            for i in range(k):
                y[sig[i]] = x[i]
            x = tuple(y)
        ell = len(orbit)
        for j in range(ell):
            mult[Fraction(j, ell)] += 1
    assert sum(mult.values()) == d ** k
    return dict(mult)


def part_A():
    print("(A) spectral lemma check, k = 4 tensor factors, d = 4")
    perms = list(itertools.permutations(range(4)))
    spec = {p: spectrum_mult(p, 4) for p in perms}
    bad = 0
    for p in perms:
        for q in perms:
            sp, sq = spec[p], spec[q]
            # does there exist a unimodular c with sp = c * sq ?  c must map eigenvalue set to eigenvalue set;
            # all eigenvalues are roots of unity of order | 12, so test c = exp(2 pi i b/24), b = 0..23 (covers lcm).
            found = []
            for b in range(24):
                shifted = Counter()
                for ang, m in sq.items():
                    shifted[(ang + Fraction(b, 24)) % 1] += m
                if dict(shifted) == sp:
                    found.append(b)
            same = ctype(p) == ctype(q)
            ok = (same and found == [0]) or (not same and not found)
            bad += not ok
    print(f"    24 x 24 pairs checked; violations of [spec P(p) = c spec P(q) <=> c=1 and same cycle type]: {bad}")
    for t in sorted({ctype(p) for p in perms}):
        p = next(q for q in perms if ctype(q) == t)
        print(f"    cycle type {t}: spectrum {{angle: mult}} = { {str(k): v for k, v in sorted(spectrum_mult(p, 4).items())} }")
    assert bad == 0


# ----------------------------------------------------------------------------- (B) cycle-type classification
def violating_cut(p, n):
    """Return an m-subset S with p(S) = S and ctype(p|S) != ctype(p|S^c), or None."""
    m = n // 2
    for S in itertools.combinations(range(n), m):
        if {p[i] for i in S} == set(S):
            Sc = [i for i in range(n) if i not in S]
            if ctype(p, S) != ctype(p, Sc):
                return S
    return None


def has_invariant_cut(p, n):
    m = n // 2
    return any({p[i] for i in S} == set(S) for S in itertools.combinations(range(n), m))


def admissible(p, n):
    """pi and all its powers pass the cut test (power closure is needed since pi^s is also a symmetry)."""
    for s in range(1, order(p) + 1):
        if violating_cut(power(p, s), n) is not None:
            return False, s
    return True, None


def partitions(n, maxpart=None):
    maxpart = n if maxpart is None else maxpart
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def rep_of_type(lam, n):
    cyc, s = [], 0
    for l in lam:
        cyc.append(tuple(range(s, s + l)))
        s += l
    return perm_from_cycles(cyc, n)


def part_B(n=8):
    print(f"\n(B) cycle types of S_{n}: cut test (m = {n // 2}) and power closure")
    allowed = []
    for lam in partitions(n):
        p = rep_of_type(lam, n)
        S = violating_cut(p, n)
        ok, s = admissible(p, n)
        chi_forced = has_invariant_cut(p, n)
        tag = "ADMISSIBLE" if ok else ("fails cut test" if S is not None else f"fails via power pi^{s}")
        extra = f" witness S={S}" if S is not None else ""
        print(f"    {'.'.join(map(str, sorted(lam))):>14}  {tag}{extra}{'  (chi(pi)=1 forced)' if ok and chi_forced else ''}")
        if ok:
            allowed.append(tuple(sorted(lam)))
    print(f"    admissible cycle types: {allowed}")
    return set(allowed)


# ----------------------------------------------------------------------------- (C) named groups on 8 points
def gf8():
    # F_8 = F_2[x]/(x^3+x+1), elements 0..7 as bit vectors
    def mul(a, b):
        r = 0
        for i in range(3):
            if (b >> i) & 1:
                r ^= a << i
        for i in (4, 3):
            if (r >> i) & 1:
                r ^= 0b1011 << (i - 3)
        return r
    return mul


def named_groups():
    n = 8
    G = {}
    G["Z8 (regular)"] = [perm_from_cycles([tuple(range(8))], n)]
    G["Z4xZ2 (regular)"] = [tuple((i + 1) % 4 + 4 * (i // 4) for i in range(8)), tuple((i + 4) % 8 for i in range(8))]
    G["Z2^3 (regular, translations of F_2^3)"] = [tuple(i ^ t for i in range(8)) for t in (1, 2, 4)]
    # Q8 regular: left multiplication on Q8 = {+-1,+-i,+-j,+-k}
    q = {}
    names = ["1", "i", "j", "k"]
    table = {("1", x): (1, x) for x in names}
    table.update({(x, "1"): (1, x) for x in names})
    table.update({("i", "i"): (-1, "1"), ("j", "j"): (-1, "1"), ("k", "k"): (-1, "1"),
                  ("i", "j"): (1, "k"), ("j", "i"): (-1, "k"), ("j", "k"): (1, "i"), ("k", "j"): (-1, "i"),
                  ("k", "i"): (1, "j"), ("i", "k"): (-1, "j")})
    elems = [(s, x) for s in (1, -1) for x in names]
    idx = {e: i for i, e in enumerate(elems)}

    def qmul(a, b):
        s, x = table[(a[1], b[1])]
        return (a[0] * b[0] * s, x)
    G["Q8 (regular)"] = [tuple(idx[qmul(g, e)] for e in elems) for g in [(1, "i"), (1, "j")]]
    G["D4 (regular, order 8)"] = [tuple((i + 1) % 4 + 4 * (i // 4) for i in range(8)),
                                  tuple(((-(i % 4)) % 4) + 4 * (1 - i // 4) for i in range(8))]
    G["D8 (octagon, order 16)"] = [perm_from_cycles([tuple(range(8))], n), tuple((-i) % 8 for i in range(8))]
    mul = gf8()
    a = 2  # generator of F_8^*
    G["AGL(1,8) (order 56)"] = [tuple(i ^ 1 for i in range(8)), tuple(mul(a, i) for i in range(8))]
    G["AGammaL(1,8) (order 168)"] = G["AGL(1,8) (order 56)"] + [tuple(mul(i, i) for i in range(8))]
    lin = []
    for M in [((0, 1, 0), (1, 0, 0), (0, 0, 1)), ((1, 1, 0), (0, 1, 0), (0, 0, 1)), ((0, 0, 1), (1, 0, 0), (0, 1, 0))]:
        def app(v, M=M):
            bits = [(v >> k) & 1 for k in range(3)]
            return sum(((sum(M[r][c] * bits[c] for c in range(3)) % 2) << r) for r in range(3))
        lin.append(tuple(app(v) for v in range(8)))
    G["AGL(3,2) (order 1344)"] = [tuple(i ^ 1 for i in range(8))] + lin
    # projective line over F_7: points 0..6 and 7 = infinity
    inv7 = {x: pow(x, 5, 7) for x in range(1, 7)}

    def mob(f):
        return tuple(f(x) for x in range(8))
    t = mob(lambda x: 7 if x == 7 else (x + 1) % 7)
    s = mob(lambda x: 7 if x == 0 else (0 if x == 7 else (-inv7[x]) % 7))
    m2 = mob(lambda x: 7 if x == 7 else (2 * x) % 7)
    m3 = mob(lambda x: 7 if x == 7 else (3 * x) % 7)
    G["PSL(2,7) (order 168)"] = [t, s, m2]
    G["PGL(2,7) (order 336)"] = [t, s, m3]
    G["<(01)(23)(45)(67)> (order 2)"] = [perm_from_cycles([(0, 1), (2, 3), (4, 5), (6, 7)], n)]
    G["Z2 wr Z4 pairs-block (order 64)"] = [perm_from_cycles([(0, 1)], n), perm_from_cycles([(0, 2, 4, 6), (1, 3, 5, 7)], n)]
    G["S8"] = [perm_from_cycles([(0, 1)], n), perm_from_cycles([tuple(range(8))], n)]
    G["A8"] = [perm_from_cycles([(0, 1, 2)], n), perm_from_cycles([tuple(range(1, 8))], n)]
    return G


def part_C(allowed):
    print("\n(C) named groups on 8 points (plain party action, trivial local action)")
    n = 8
    res = {}
    for name, gens in named_groups().items():
        # first test generators and short words for a quick witness (big groups)
        witness = None
        if name in ("S8", "A8"):
            witness = next(g for g in gens if ctype(g) not in allowed)
        if witness is None:
            Gs = closure(gens, n)
            bad = [g for g in Gs if ctype(g) not in allowed]
            types = Counter(ctype(g) for g in Gs)
            if bad:
                witness = min(bad, key=lambda g: (len([c for c in cycles(g) if len(c) > 1]), g))
            dim = Fraction(sum(4 ** len(cycles(g)) for g in Gs), len(Gs))
            order_ = len(Gs)
        else:
            Gs, types, dim, order_ = None, None, None, {"S8": 40320, "A8": 20160}.get(name, "?")
        if witness is not None:
            S = violating_cut(witness, n)
            if S is None:
                ok, s = admissible(witness, n)
                S = violating_cut(power(witness, s), n)
                wdesc = f"pi={cycles(witness)} (type {ctype(witness)}), pi^{s} violates S={S}"
            else:
                wdesc = f"pi={[c for c in cycles(witness) if len(c) > 1]} (type {ctype(witness)}), S={S}"
            print(f"    {name:42s} |G|={order_:>6}  EXCLUDED  witness {wdesc}")
            res[name] = False
        else:
            print(f"    {name:42s} |G|={order_:>6}  not excluded by Thm 1; element types {dict(types)}; "
                  f"dim of plain-invariant subspace (d=4) = {dim}")
            res[name] = True
    return res


# ----------------------------------------------------------------------------- (D) sanity on explicit AME states
def max_err(psi, n, d):
    m = n // 2
    worst = 0.0
    for S in itertools.combinations(range(n), m):
        Sc = [i for i in range(n) if i not in S]
        M = psi.transpose(list(S) + Sc).reshape(d ** m, -1)
        worst = max(worst, np.abs(d ** m * M @ M.conj().T - np.eye(d ** m)).max())
    return worst


def ame43():
    psi = np.zeros((3,) * 4, complex)
    for i in range(3):
        for j in range(3):
            psi[i, j, (i + j) % 3, (i + 2 * j) % 3] = 1
    return psi / np.linalg.norm(psi)


def ame44():
    F4 = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]  # multiplication table of F_4
    psi = np.zeros((4,) * 4, complex)
    for i in range(4):
        for j in range(4):
            psi[i, j, i ^ j, i ^ F4[2][j]] = 1
    return psi / np.linalg.norm(psi)


def graph_state(adj, n):
    psi = np.zeros(2 ** n, complex)
    for x in range(2 ** n):
        bits = [(x >> (n - 1 - k)) & 1 for k in range(n)]
        e = sum(bits[a] * bits[b] for a, b in adj)
        psi[x] = (-1) ** e
    return (psi / np.linalg.norm(psi)).reshape((2,) * n)


def ame62():
    n = 6
    pairs = list(itertools.combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        adj = [pairs[k] for k in range(len(pairs)) if (mask >> k) & 1]
        if len(adj) < 9:
            continue
        psi = graph_state(adj, n)
        if max_err(psi, n, 2) < 1e-10:
            return psi, adj
    raise RuntimeError


def perm_expect(psi, p):
    n = psi.ndim
    # (P_p psi)(x_{p(0)},...,) : move factor i to position p(i)
    inv = [0] * n
    for i in range(n):
        inv[p[i]] = i
    return np.vdot(psi, psi.transpose(inv))


def part_D():
    print("\n(D) NUMERICAL sanity check (floating point, tolerance 1e-9; not used in any proof): permutation "
          "symmetries (|<psi|P_pi|psi>| = 1) of explicit AME states")
    psi62, adj = ame62()
    for name, psi, d in [("AME(4,3) OA state", ame43(), 3), ("AME(4,4) OA state", ame44(), 4),
                         (f"AME(6,2) graph state {adj}", psi62, 2)]:
        n = psi.ndim
        assert max_err(psi, n, d) < 1e-10
        allowed_n = {tuple(sorted(l)) for l in partitions(n) if admissible(rep_of_type(l, n), n)[0]}
        syms = [p for p in itertools.permutations(range(n)) if abs(abs(perm_expect(psi, p)) - 1) < 1e-9]
        tys = Counter(ctype(p) for p in syms)
        phases = {ctype(p): np.round(perm_expect(psi, p), 6) for p in syms}
        viol = [t for t in tys if t not in allowed_n]
        print(f"    {name}: max_err {max_err(psi, n, d):.1e}; {len(syms)} symmetries, types {dict(tys)}; "
              f"admissible types for n={n}: {sorted(allowed_n)}; violations: {viol}")
        print(f"        characters chi(pi) by type (one representative each): {phases}")
        assert not viol
        # chi must be 1 when pi fixes an m-set
        for p in syms:
            if has_invariant_cut(p, n):
                assert abs(perm_expect(psi, p) - 1) < 1e-9
    print("    all symmetries of the test states are admissible and chi = 1 where a cut is fixed: OK")


# ----------------------------------------------------------------------------- (E) global-twist spectral criterion
def twisted_spectrum(v_eigs, lam):
    """Eigenvalues (as complex numbers) of V^{(x)k} P(sigma) for sigma of cycle type lam, V = diag(v_eigs)."""
    total = [1.0 + 0j]
    for l in lam:
        evs = []
        for w in itertools.product(range(len(v_eigs)), repeat=l):
            # necklace orbit representative: count each orbit once
            rots = [w[i:] + w[:i] for i in range(l)]
            if w != min(rots):
                continue
            per = next(p for p in range(1, l + 1) if w[p:] + w[:p] == w)
            val = np.prod([v_eigs[i] for i in w])
            # on the orbit span (dim per) V^{(x)l} acts as val and the l-cycle as a per-cycle:
            # (V^{(x)l} C)^{per} = val^{per} on the span -> eigenvalues val * exp(2 pi i k/per)?  No:
            # C^{per} = 1 on the span and V^{(x)l} = val * 1 commutes with C, so eigenvalues val * omega_per^k.
            evs += [val * np.exp(2j * np.pi * k / per) for k in range(per)]
        total = [a * b for a in total for b in evs]
    return np.array(total)


def brute_twisted(V, sig, d):
    k = len(sig)
    D = d ** k
    P = np.zeros((D, D))
    for idx in itertools.product(range(d), repeat=k):
        out = [0] * k
        for i in range(k):
            out[sig[i]] = idx[i]
        P[np.ravel_multi_index(out, (d,) * k), np.ravel_multi_index(idx, (d,) * k)] = 1
    W = V
    for _ in range(k - 1):
        W = np.kron(W, V)
    return np.linalg.eigvals(W @ P)


def same_multiset(a, b, tol=1e-8):
    a = sorted(a, key=lambda z: (round(np.angle(z), 6), round(abs(z), 6)))
    b = sorted(b, key=lambda z: (round(np.angle(z), 6), round(abs(z), 6)))
    return len(a) == len(b) and all(abs(x - y) < tol for x, y in zip(a, b))


def part_E():
    print("\n(E) global twist V^{(x)n} P_pi: closed-form spectrum of V^{(x)k}P(sigma) vs brute force")
    rng = np.random.default_rng(1)
    ok = 0
    for d in (2, 3):
        for sig in itertools.permutations(range(3)):
            v = np.exp(2j * np.pi * rng.random(d))
            Q, _ = np.linalg.qr(rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)))
            V = Q @ np.diag(v) @ Q.conj().T
            lam = [len(c) for c in cycles(sig)]
            ok += same_multiset(twisted_spectrum(v, lam), brute_twisted(V, sig, d))
    print(f"    {ok}/12 random (d, sigma) cases agree")
    assert ok == 12
    # example: twisted transposition can pass the trace test but not the spectral test; show the criterion
    v = np.array([1, 1, -1, -1], complex)
    lamS, lamSc = (2, 1, 1), (1, 1, 1, 1)
    a, b = twisted_spectrum(v, lamS), twisted_spectrum(v, lamSc)
    print(f"    V=diag(1,1,-1,-1), pi=(01): tr on S={a.sum():.1f}, on S^c={b.sum():.1f}; "
          f"spectra equal up to a phase c in {{+-1,+-i}}? "
          f"{any(same_multiset(a, c * b) for c in (1, -1, 1j, -1j))}")


if __name__ == "__main__":
    part_A()
    allowed = part_B(8)
    part_C(allowed)
    part_D()
    part_E()
    print("\nALL CHECKS PASSED")
