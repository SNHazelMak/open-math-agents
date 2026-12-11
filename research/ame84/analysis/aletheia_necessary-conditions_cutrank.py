"""Aletheia necessary-conditions (draft_2), part 3: single-cut invertibility test for plain party-symmetric ansatze.

Setting.  G <= S_8 acts on (C^4)^{(x)8} by P_g (trivial local action), chi: G -> C^* a linear character, and
V(G, chi) = {psi : P_g psi = chi(g) psi for all g}.  If an AME(8,4) state lies in V(G, chi), then for each of the 35
cuts S its flattening F_S(psi) is 16^{-1} x unitary, in particular invertible.  So a NECESSARY condition for
V(G, chi) to contain an AME state is that det F_S does not vanish identically on V(G, chi), for every cut S
(Prop. 3.3 of draft_2; Lemma 3.2 upgrades invertible to unitary for one cut).

Method (exact, rigorous in the direction 'not identically zero').  Fix a prime p with 56 | p - 1 and a primitive
56-th root of unity w in F_p (ring map Z[zeta_56] -> F_p).  psi_r = sum_g chi(g)^{-1} P_g r, r in F_p^{65536}
random, is the reduction mod p of an element sum_x r_x b_x of V(G, chi) whose basis vectors b_x have entries in
Z[zeta]; det F_S(sum_x c_x b_x) is a polynomial in c with Z[zeta] coefficients.  If its reduction is nonzero at
c = r (rank 256 over F_p) the polynomial is nonzero over C.  A rank < 256 mod p is NOT a proof of anything (it is
reported, and would require an exact structural argument).

Characters: all linear characters chi of G with chi(g) = 1 for every g fixing a 4-set (Theorem 1) and
chi(g) = +-1 for every g swapping a 4-set with its complement (Lemma 3.1) are tested; the others are already
excluded.
Run: py analysis\\aletheia_necessary-conditions_cutrank.py  (output saved next to it as .out)
"""
from __future__ import annotations

import importlib.util
import itertools
import pathlib
import sys

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("perm", HERE / "aletheia_necessary-conditions_perm.py")
PM = importlib.util.module_from_spec(spec)
spec.loader.exec_module(PM)


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


P = 2 ** 31 - 1
while not (is_prime(P) and (P - 1) % 56 == 0):
    P -= 1
# primitive 56th root of unity mod P
for gcand in range(2, 1000):
    w = pow(gcand, (P - 1) // 56, P)
    if all(pow(w, 56 // q, P) != 1 for q in (2, 7)):
        break
W56 = w
N, D = 8, 4
CUTS = [S for S in itertools.combinations(range(N), 4) if 0 in S]  # 35 unordered cuts


def rank_mod_p(M):
    M = M.copy() % P
    rows, cols = M.shape
    r = 0
    for c in range(cols):
        piv = np.nonzero(M[r:, c])[0]
        if len(piv) == 0:
            continue
        k = r + piv[0]
        if k != r:
            M[[r, k]] = M[[k, r]]
        inv = pow(int(M[r, c]), P - 2, P)
        M[r] = (M[r] * inv) % P
        f = M[:, c].copy()
        f[r] = 0
        M = (M - np.outer(f, M[r]) % P) % P
        r += 1
        if r == rows:
            break
    return r


def apply_perm(v, p):
    inv = [0] * N
    for i in range(N):
        inv[p[i]] = i
    return v.transpose(inv)


def characters(gens, G):
    """All linear characters with values in mu_56 (all groups tested here have abelianisation exponent dividing 56).
    Values are stored as exponents e (chi = w^e, w primitive 56th root).  Brute force over generator images,
    consistency checked by BFS over the group."""
    out = []
    e_id = tuple(range(N))
    for imgs in itertools.product(range(56), repeat=len(gens)):
        chi = {e_id: 0}
        frontier, ok = [e_id], True
        while frontier and ok:
            new = []
            for g in frontier:
                for h, e in zip(gens, imgs):
                    k = PM.compose(h, g)
                    v = (chi[g] + e) % 56
                    if k in chi:
                        if chi[k] != v:
                            ok = False
                            break
                    else:
                        chi[k] = v
                        new.append(k)
                if not ok:
                    break
            frontier = new
        if ok and len(chi) == len(G):
            out.append(chi)
    return out


def fixes_cut(g):
    return any({g[i] for i in S} == set(S) for S in itertools.combinations(range(N), 4))


def swaps_cut(g):
    return any(not ({g[i] for i in S} & set(S)) for S in itertools.combinations(range(N), 4))


def admissible_char(chi):
    for g, e in chi.items():
        if fixes_cut(g) and e != 0:
            return False
        if swaps_cut(g) and e not in (0, 28):
            return False
    return True


def run():
    print(f"prime p = {P} (56 | p-1), primitive 56th root w = {W56}")
    groups = PM.named_groups()
    names = ["Z8 (regular)", "Z4xZ2 (regular)", "Z2^3 (regular, translations of F_2^3)", "Q8 (regular)",
             "D4 (regular, order 8)", "<(01)(23)(45)(67)> (order 2)", "AGL(1,8) (order 56)",
             "AGammaL(1,8) (order 168)", "PSL(2,7) (order 168)"]
    rng = np.random.default_rng(2026)
    summary = []
    for name in names:
        gens = groups[name]
        G = PM.closure(gens, N)
        if name.startswith("AGammaL") or name.startswith("PSL"):
            chars = [{g: 0 for g in G}]  # perfect (PSL) / forced trivial (AGammaL, Cor. 1.4): only trivial chi
        else:
            chars = characters(gens, G)
        adm = [c for c in chars if admissible_char(c)]
        print(f"\n{name}: |G| = {len(G)}; linear characters: {len(chars)}; admissible (Thm 1 + Lemma 3.1): {len(adm)}")
        swap_types = sorted({PM.ctype(g) for g in G if swaps_cut(g)})
        print(f"    cycle types of cut-swapping elements: {swap_types}")
        for chi in adm:
            vals = {PM.ctype(g): chi[g] for g in gens}
            r = rng.integers(0, P, size=(D,) * N, dtype=np.int64)
            psi = np.zeros_like(r)
            for g, e in chi.items():
                coef = pow(W56, (-e) % 56, P)
                psi = (psi + coef * apply_perm(r, g)) % P
            # verify invariance P_g psi = chi(g) psi on generators
            for g in gens:
                assert np.array_equal(apply_perm(psi, g) % P, (pow(W56, chi[g], P) * psi) % P), name
            if not psi.any():
                print(f"    chi (exponents of w on generators {vals}): V(G,chi) = 0 mod p (empty)")
                summary.append((name, "empty"))
                continue
            ranks = []
            for S in CUTS:
                Sc = [i for i in range(N) if i not in S]
                M = psi.transpose(list(S) + Sc).reshape(256, 256)
                ranks.append(rank_mod_p(M))
            full = all(rk == 256 for rk in ranks)
            print(f"    chi exponents (w^e, w = e^(2 pi i/56)) on generators: {[chi[g] for g in gens]}; "
                  f"min cut rank mod p over 35 cuts = {min(ranks)}; "
                  f"{'ALL 35 FULL RANK -> no single-cut invertibility obstruction' if full else 'DEFICIENT (unproved)'}")
            summary.append((name, full))
    print("\nsummary:", summary)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    sys.stdout.reconfigure(line_buffering=True)
    run()
