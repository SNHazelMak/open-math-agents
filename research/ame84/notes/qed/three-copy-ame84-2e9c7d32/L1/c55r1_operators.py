"""L1 operator-level checks of Pandya arXiv:2612.37243v1, Appendix A and Lemma 1.

Exact integer arithmetic (numpy int64, small entries) for d = 2, 3, 4, 5, except the
two clearly marked NUMERICAL eigenvalue sanity checks at the end.

Conventions (used consistently in every L1 script):
  * basis |x1 x2 x3> of three copies of C^d;
  * a permutation g of the copies {0,1,2} (tuple of images) acts by
    P_g |x_0 x_1 x_2> = |y>, y_{g(a)} = x_a, so P_g P_h = P_{g o h};
  * letters  e, r=(0 1 2), r2=r o r, s=(0 1), rs=r o s, r2s=r2 o s;
  * pi(r)=diag(w, w^2) (w = exp(2 pi i/3)), pi(s)=sigma_x, pi multiplicative.
Elements of Z[w] are pairs (a, b) = a + b w with w^2 = -1 - w.
"""

import itertools
import numpy as np

LETTERS = ["e", "r", "r2", "s", "rs", "r2s"]


def compose(g, h):
    return tuple(g[h[a]] for a in range(3))


E = (0, 1, 2)
R = (1, 2, 0)
S = (1, 0, 2)
R2 = compose(R, R)
PERM = {"e": E, "r": R, "r2": R2, "s": S, "rs": compose(R, S), "r2s": compose(R2, S)}


def perm_op(g, d):
    n = d ** 3
    P = np.zeros((n, n), dtype=np.int64)
    for x in itertools.product(range(d), repeat=3):
        y = [0, 0, 0]
        for a in range(3):
            y[g[a]] = x[a]
        P[(y[0] * d + y[1]) * d + y[2], (x[0] * d + x[1]) * d + x[2]] = 1
    return P


def ptrans3(O, d):
    T = O.reshape([d] * 6).transpose(0, 1, 5, 3, 4, 2)
    return T.reshape(d ** 3, d ** 3)


def ptrace3(O, d):
    T = O.reshape([d] * 6)
    return np.einsum("abxcdx->abcd", T).reshape(d * d, d * d)


# ---- Z[w] matrices -------------------------------------------------------
def zmul(X, Y):
    a1, b1 = X
    a2, b2 = Y
    bb = b1 @ b2
    return (a1 @ a2 - bb, a1 @ b2 + b1 @ a2 - bb)


def zdag(X):
    a, b = X
    return ((a - b).T.copy(), (-b).T.copy())


def zeq(X, Y):
    return np.array_equal(X[0], Y[0]) and np.array_equal(X[1], Y[1])


def zscale(c, X):
    return (c * X[0], c * X[1])


W_POW = [(1, 0), (0, 1), (-1, -1)]  # w^0, w^1, w^2


def pi_matrix(letter):
    """pi(letter) as a 2x2 Z[w] matrix built multiplicatively from pi(r), pi(s)."""
    I2 = (np.eye(2, dtype=np.int64), np.zeros((2, 2), dtype=np.int64))
    pr = (np.array([[0, 0], [0, -1]], dtype=np.int64), np.array([[1, 0], [0, -1]], dtype=np.int64))
    ps = (np.array([[0, 1], [1, 0]], dtype=np.int64), np.zeros((2, 2), dtype=np.int64))
    words = {"e": [], "r": [pr], "r2": [pr, pr], "s": [ps], "rs": [pr, ps], "r2s": [pr, pr, ps]}
    out = I2
    for f in words[letter]:
        out = zmul(out, f)
    return out


def kron_z(Pi, P):
    return (np.kron(Pi[0], P), np.kron(Pi[1], P))


def zadd(X, Y):
    return (X[0] + Y[0], X[1] + Y[1])


def main():
    # group relations, letters are distinct and form S_3
    assert compose(R, compose(R, R)) == E and compose(S, S) == E
    assert compose(S, compose(R, S)) == R2
    assert len(set(PERM.values())) == 6
    print("letters as permutations (images of copies 0,1,2):", PERM)
    for d in [2, 3, 4, 5]:
        D = d ** 3
        I = np.eye(D, dtype=np.int64)
        P = {L: perm_op(PERM[L], d) for L in LETTERS}
        # homomorphism on all products
        for g, h in itertools.product(LETTERS, repeat=2):
            gh = compose(PERM[g], PERM[h])
            k = [L for L in LETTERS if PERM[L] == gh][0]
            assert np.array_equal(P[g] @ P[h], P[k])
        # ordinary scalars
        X = sum(P[L] for L in LETTERS)
        sgn = {"e": 1, "r": 1, "r2": 1, "s": -1, "rs": -1, "r2s": -1}
        Y = sum(sgn[L] * P[L] for L in LETTERS)
        for Z in (X, Y):
            assert np.array_equal(Z, Z.T) and np.array_equal(Z @ Z, 6 * Z)
        # pi is a homomorphism too
        for g, h in itertools.product(LETTERS, repeat=2):
            gh = compose(PERM[g], PERM[h])
            k = [L for L in LETTERS if PERM[L] == gh][0]
            assert zeq(zmul(pi_matrix(g), pi_matrix(h)), pi_matrix(k))
        M = None
        for L in LETTERS:
            term = kron_z(pi_matrix(L), P[L])
            M = term if M is None else zadd(M, term)
        assert zeq(zdag(M), M) and zeq(zmul(M, M), zscale(6, M))
        # entries of M as letter combinations (coefficient of each letter in Z[w])
        ent = {}
        for j, k in itertools.product(range(2), repeat=2):
            ent[j, k] = {L: (int(pi_matrix(L)[0][j, k]), int(pi_matrix(L)[1][j, k])) for L in LETTERS}
        if d == 2:
            print("M entries (letter: a+b w):")
            for key, v in ent.items():
                print("  ", "ABCD"[2 * key[0] + key[1]], {L: c for L, c in v.items() if c != (0, 0)})
        # Lemma 1: partial trace over copy 3
        for L in LETTERS:
            g = PERM[L]
            tr = ptrace3(P[L], d)
            swap2 = perm_op(S, d).reshape([d] * 6)[:, :, 0, :, :, 0].reshape(d * d, d * d)
            id2 = np.eye(d * d, dtype=np.int64)
            if g[2] == 2:
                expect = d * (id2 if g[0] == 0 else swap2)
            else:
                expect = swap2 if L in ("r", "r2") else id2
            assert np.array_equal(tr, expect), (d, L)
        # transposed family
        V = np.zeros((D, d), dtype=np.int64)
        for a, b in itertools.product(range(d), repeat=2):
            V[(a * d + b) * d + b, a] = 1
        Wm = P["s"] @ V
        Vp, Vm = V + Wm, V - Wm
        G = {L: ptrans3(P[L], d) for L in LETTERS}
        assert np.array_equal(G["e"], P["e"]) and np.array_equal(G["s"], P["s"])
        images = {"WV*": Wm @ V.T, "VW*": V @ Wm.T, "WW*": Wm @ Wm.T, "VV*": V @ V.T}
        found = {L: [k for k, v in images.items() if np.array_equal(G[L], v)] for L in ("r", "r2", "rs", "r2s")}
        assert found == {"r": ["WV*"], "r2": ["VW*"], "rs": ["WW*"], "r2s": ["VV*"]}, found
        rows = {
            "X'": (d + 1, -1, -1, d + 1, -1, -1),
            "Y'": (d - 1, 1, 1, 1 - d, -1, -1),
            "A'": (0, 1, 1, 0, 1, 1),
            "B'": (0, -1, 1, 0, 1, -1),
            "C'": (0, 1, -1, 0, 1, -1),
            "D'": (0, -1, -1, 0, 1, 1),
        }
        Gam = {k: sum(c * G[L] for c, L in zip(row, LETTERS)) for k, row in rows.items()}
        assert np.array_equal(Vp.T @ Vp, 2 * (d + 1) * np.eye(d, dtype=np.int64))
        assert np.array_equal(Vm.T @ Vm, 2 * (d - 1) * np.eye(d, dtype=np.int64))
        assert np.array_equal(P["s"] @ Vp, Vp) and np.array_equal(P["s"] @ Vm, -Vm)
        assert np.array_equal(Gam["X'"], (d + 1) * (I + P["s"]) - Vp @ Vp.T)
        assert np.array_equal(Gam["Y'"], (d - 1) * (I - P["s"]) - Vm @ Vm.T)
        assert np.array_equal(Gam["X'"] @ Gam["X'"], 2 * (d + 1) * Gam["X'"])
        assert np.array_equal(Gam["Y'"] @ Gam["Y'"], 2 * (d - 1) * Gam["Y'"])
        Zst = np.vstack([Vp, -Vm])
        Mp = np.block([[Gam["A'"], Gam["B'"]], [Gam["C'"], Gam["D'"]]])
        assert np.array_equal(Mp, Zst @ Zst.T)
        assert np.array_equal(Zst.T @ Zst, 4 * d * np.eye(d, dtype=np.int64))
        assert np.array_equal(Mp @ Mp, 4 * d * Mp) and np.array_equal(Mp, Mp.T)
        # ranks: X^Gamma, Y^Gamma projector multiples; record traces/(scale)
        rk = lambda Z, c: int(np.trace(Z)) // c
        print(f"d={d}: P_g homomorphism; X,Y,M Hermitian with square 6x; Lemma-1 partial traces;"
              f" Gamma images {found}; X'^G,Y'^G,M'^G identities hold;"
              f" ranks X^G={rk(Gam[chr(88)+chr(39)], 2*(d+1))}, Y^G={rk(Gam[chr(89)+chr(39)], 2*(d-1)) if d>1 else 0},"
              f" M'^G={rk(Mp, 4*d)}")

    # ---- NUMERICAL sanity: the singlet contractions are PSD -------------------
    w = np.exp(2j * np.pi / 3)
    for d in [2, 3]:
        P = {L: perm_op(PERM[L], d).astype(complex) for L in LETTERS}
        ent = {}
        for j, k in itertools.product(range(2), repeat=2):
            ent[j, k] = sum((pi_matrix(L)[0][j, k] + pi_matrix(L)[1][j, k] * w) * P[L] for L in LETTERS)
        A, B, C, Dd = ent[0, 0], ent[0, 1], ent[1, 0], ent[1, 1]
        N = 0.5 * (np.kron(A, Dd) + np.kron(Dd, A) - np.kron(B, C) - np.kron(C, B))
        ev = np.linalg.eigvalsh((N + N.conj().T) / 2)
        herm = np.abs(N - N.conj().T).max()
        G = {L: ptrans3(perm_op(PERM[L], d), d).astype(float) for L in LETTERS}
        prim = {}
        for name, row in {"A": (0, 1, 1, 0, 1, 1), "B": (0, -1, 1, 0, 1, -1),
                          "C": (0, 1, -1, 0, 1, -1), "D": (0, -1, -1, 0, 1, 1)}.items():
            prim[name] = sum(c * G[L] for c, L in zip(row, LETTERS))
        Np = 0.5 * (np.kron(prim["A"], prim["D"]) + np.kron(prim["D"], prim["A"])
                    - np.kron(prim["B"], prim["C"]) - np.kron(prim["C"], prim["B"]))
        evp = np.linalg.eigvalsh((Np + Np.T) / 2)
        print(f"NUMERICAL d={d}: Delta herm err {herm:.1e}, min eig {ev.min():.3e};"
              f" Delta'^Gamma sym err {np.abs(Np-Np.T).max():.1e}, min eig {evp.min():.3e}")
    print("ALL EXACT OPERATOR CHECKS PASSED")


if __name__ == "__main__":
    main()
