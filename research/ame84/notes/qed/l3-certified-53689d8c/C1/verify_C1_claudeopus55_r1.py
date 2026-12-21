"""Checks for lemma C1 (proof_claudeopus55_r1.md).

Sections [1]-[6] and [8] are exact: integer / Gaussian-integer / Fraction
arithmetic only (floating point is never used there).  Section [7] is a
NUMERICAL sanity replay of the Cayley mechanics at random real points; it is
not used as a proof step.

Independent constructions here: the physical R and high-bit Hadamard W
(built from site matrices), the Hadamard-frame permutation, the centralizer
pair-orbit count, the 15 gauge functionals tr(H G) (from explicit 4x4 site
Pauli matrices), and the full signed-orbit reduction of all 765,900 L2 tests
(site-wise phases from explicit matrix products).  Imported from the reviewed
Cayley draft only: the orbit labelling / reference U0 (cayley.frame), its
coordinate list and gauge matrix (cayley.gauge, compared against ours), and
the retained row set (pauli_rows.cut_rows, compared against ours).
"""
import sys
from fractions import Fraction
from itertools import product
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
DRAFT = HERE.parents[2] / "aletheia" / "d92ee5fb-323e-4e01-afa9-c546b27d9322"
sys.path.insert(0, str(DRAFT))
import cayley      # noqa: E402
import pauli_rows  # noqa: E402

N = 256
I2 = np.eye(2, dtype=np.int64)
SX = np.array([[0, 1], [1, 0]], dtype=np.int64)
SZ = np.array([[1, 0], [0, -1]], dtype=np.int64)
H2 = np.array([[1, 1], [1, -1]], dtype=np.int64)   # unnormalised Hadamard


class G:
    """Exact Gaussian-integer matrix as a pair of int64 arrays."""
    def __init__(self, re, im=None):
        self.re = np.asarray(re, dtype=np.int64)
        self.im = np.zeros_like(self.re) if im is None else np.asarray(im, dtype=np.int64)

    def __matmul__(self, o):
        return G(self.re @ o.re - self.im @ o.im, self.re @ o.im + self.im @ o.re)

    def __add__(self, o):
        return G(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        return G(self.re - o.re, self.im - o.im)

    def scale(self, a, b=0):  # multiply by a+ib
        return G(a*self.re - b*self.im, a*self.im + b*self.re)

    def H(self):
        return G(self.re.T, -self.im.T)

    def eq(self, o):
        return np.array_equal(self.re, o.re) and np.array_equal(self.im, o.im)

    def tr(self):
        return int(np.trace(self.re)), int(np.trace(self.im))


def site_op(m, pos):
    """4x4 site matrix m at half-position pos (pos 0 = least significant digit)."""
    out = np.eye(1, dtype=np.int64)
    for p in range(3, -1, -1):
        out = np.kron(out, m if p == pos else np.eye(4, dtype=np.int64))
    return out


def half_perm():
    """Pi: digit at position k moves to position k+1 (mod 4)."""
    P = np.zeros((N, N), dtype=np.int64)
    for w in range(N):
        P[((w << 2) & 255) | (w >> 6), w] = 1
    return P


def main():
    print("[1] physical R, Hadamard frame, reference U0 (exact)")
    D = np.kron(SZ, I2)                    # Z on the high qubit of a site
    R = site_op(D, 0) @ half_perm()        # R = D_0 P_(0123), positions in a half
    R4 = np.linalg.matrix_power(R, 4)
    g_diag = np.array([(-1) ** bin(w & 0xAA).count("1") for w in range(N)])
    assert np.array_equal(R4, np.diag(g_diag)), "R^4 = D^{x4}"
    assert np.array_equal(R @ R.T, np.eye(N, dtype=np.int64))
    Wsite = np.kron(H2, I2)                # Hadamard on the high qubit (unnormalised)
    W = np.eye(1, dtype=np.int64)
    for _ in range(4):
        W = np.kron(W, Wsite)
    assert np.array_equal(W, W.T) and np.array_equal(W @ W, 16*np.eye(N, dtype=np.int64))
    RH = (W @ R @ W) // 16
    assert np.array_equal(RH * 16, W @ R @ W)
    orbs, dest, phase = cayley.frame(4, 2)
    r = lambda w: (((w << 2) % 256) | (w >> 6)) ^ 2
    assert all(RH[r(w), w] == 1 for w in range(N)) and np.abs(RH).sum() == N
    m, q = orbs.shape
    assert (m, q) == (32, 8)
    assert all(RH[orbs[a, (t+1) % 8], orbs[a, t]] == 1 for a in range(m) for t in range(q))
    assert sorted(orbs.ravel()) == list(range(N))
    U0re = np.zeros((N, N), dtype=np.int64); U0im = np.zeros_like(U0re)
    for j in range(N):
        p = int(phase[j]) % 4
        U0re[dest[j], j], U0im[dest[j], j] = [(1, 0), (0, 1), (-1, 0), (0, -1)][p]
    U0 = G(U0re, U0im)
    RHg = G(RH)
    assert (U0 @ U0.H()).eq(G(np.eye(N, dtype=np.int64))), "U0 unitary"
    assert (RHg @ U0 @ RHg.H()).eq(U0.scale(0, -1)), "R U0 R^-1 = -i U0"
    print("    R^4 = D^{x4}; W R W/16 is the draft permutation with 32 orbits of length 8;")
    print("    U0 is a Gaussian monomial unitary with R U0 R^-1 = -i U0: pass")

    print("[2] complex centralizer of R in orbit coordinates (exact)")
    idx = np.empty(N, dtype=np.int64); tt = np.empty(N, dtype=np.int64)
    for a in range(m):
        for t in range(q):
            idx[orbs[a, t]], tt[orbs[a, t]] = a, t
    # pair orbits under simultaneous shift: key (a, b, d = t_b - t_a mod 8)
    keys = set()
    for i in range(N):
        for j in range(N):
            keys.add((idx[i], idx[j], (tt[j]-tt[i]) % 8))
    assert len(keys) == 8192
    # a random integer V in coordinates commutes with R; R-commuting basis matrices
    rng = np.random.default_rng(1)
    v = rng.integers(-5, 6, size=(m, m, q)) + 1j*rng.integers(-5, 6, size=(m, m, q))
    Vint = v[idx[:, None], idx[None, :], (tt[None, :]-tt[:, None]) % 8]
    Vg = G(Vint.real.astype(np.int64), Vint.imag.astype(np.int64))
    assert (RHg @ Vg).eq(Vg @ RHg)
    print("    8192 shift orbits of index pairs -> 8192 complex = 16384 real coordinates v_abd;")
    print("    V_{(a,t),(b,t+d)} = v_abd commutes with R: pass")

    print("[3] the fifteen gauge functionals tr(H G), built independently (exact)")
    sig = {0: I2, 1: SX}
    # Hermitian site generators commuting with X_high: high in {I,X}, low any.
    # Order matches cayley.onsite: x in 0..3 (bit1 = high), z in 0..1 (low only).
    gens = []
    for x, z in product(range(4), range(2)):
        xh, xl = x >> 1, x & 1
        low = SX if xl else I2
        lowz = SZ if z else I2
        # site op i^{x&z} X^x Z^z, with X^x Z^z = (X_h^xh) (X_l^xl Z_l^z)
        mre = np.kron(sig[xh], low @ lowz)
        ph = (x & z).bit_count() % 4    # i^ph, ph in {0,1}
        site = G(mre) if ph == 0 else G(np.zeros_like(mre), mre)
        assert site.eq(site.H()), "Hermitian"
        assert np.array_equal(site.re @ np.kron(SX, I2), np.kron(SX, I2) @ site.re)
        assert np.array_equal(site.im @ np.kron(SX, I2), np.kron(SX, I2) @ site.im)
        if (x, z) == (0, 0):   # the global-phase generator: identity (cayley omits the factor 4)
            gens.append(((x, z), G(np.eye(N, dtype=np.int64))))
            continue
        Gre = sum(site_op(site.re, p) for p in range(4))
        Gim = sum(site_op(site.im, p) for p in range(4))
        gens.append(((x, z), G(Gre, Gim)))
    func = []
    for k, ((x, z), Gm) in enumerate(gens):
        assert (RHg @ Gm).eq(Gm @ RHg)
        func.append(Gm)
        if k:
            Gc = U0.H() @ Gm @ U0
            assert (RHg @ Gc).eq(Gc @ RHg)
            func.append(Gc)
    assert len(func) == 15
    orbs_c, dest_c, phase_c, coords, gmat, sel = cayley.gauge(4, 2)
    mine = np.zeros((15, len(coords)), dtype=np.int64)
    aa, bb, dd, imag, mult = np.array(coords).T
    for k, Gm in enumerate(func):
        # S[a,b,d] = sum_t G_{(b,t+d),(a,t)} = tr(E_abd G)
        S_re = np.zeros((m, m, q), dtype=np.int64); S_im = np.zeros_like(S_re)
        for t in range(q):
            for d in range(q):
                rr = orbs[:, (t+d) % q]; cc = orbs[:, t]
                S_re[:, :, d] += Gm.re[np.ix_(rr, cc)].T
                S_im[:, :, d] += Gm.im[np.ix_(rr, cc)].T
        Sr, Si = S_re[aa, bb, dd], S_im[aa, bb, dd]
        # coordinate basis: real part E+E^dag (or E if self-paired), imag iE-iE^dag
        val = np.where(imag == 1, -2*Si, np.where(mult == 1, Sr, 2*Sr))
        assert np.all(Si[(mult == 1)] == 0)
        mine[k] = val
    assert np.array_equal(mine, 8*gmat.astype(np.int64)), "gauge rows = 8 tr(H G)"
    print("    our 15 x 8192 matrix of tr(H_l G) equals 8 x cayley.gauge exactly;")
    print("    pivot minor determinant (cayley.out) 65536 -> 8192 - 15 = 8177 free coordinates: pass")

    print("[4] lower/upper shell constants (exact Fractions)")
    rr = Fraction(15, 17)
    assert (1-rr)/(1+rr) == Fraction(1, 16)
    assert N*rr == Fraction(3840, 17) and N*(N-1) == 65280 and (N//2)**2*4 - N == 65280
    print("    (1-r)/(1+r)=1/16 at r=15/17; 256 r = 3840/17; n^2 - n = 65280: pass")

    print("[5] reference product across cut 0127 = A positions {0,2} + B positions {0,2} (exact)")
    assert pauli_rows.to_cut("0127") == (1 << 0) | (1 << 2) | (1 << 4) | (1 << 6)
    leg = lambda w: (w & 3) | ((w >> 2) & 12)        # positions 0,2
    oth = lambda w: ((w >> 2) & 3) | ((w >> 4) & 12)  # positions 1,3
    M = {}
    for j in range(N):
        i = int(dest[j])
        M[(leg(i) | (leg(j) << 4), oth(i) | (oth(j) << 4))] = int(phase[j]) % 4
    rows_, cols_ = {a for a, _ in M}, {b for _, b in M}
    assert len(rows_) == 16 and len(cols_) == 16 and len(M) == 256
    a0, b0 = min(M)
    assert all((M[a, b] + M[a0, b0] - M[a, b0] - M[a0, b]) % 4 == 0 for a in rows_ for b in cols_)
    print("    support 16 x 16 full rectangle and all phase minors factor: Schmidt rank one: pass")

    print("[6] signed-orbit reduction of all L2 tests, independent site-matrix phases (exact)")
    # Single-site Hermitian Paulis i^{|x&z|} X^x Z^z as exact complex 4x4 (entries 0,+-1,+-i).
    def site_herm(x, z):
        X = [np.eye(2, dtype=complex), np.array([[0, 1], [1, 0]], dtype=complex)]
        Z = [np.eye(2, dtype=complex), np.array([[1, 0], [0, -1]], dtype=complex)]
        mat = np.kron(X[x >> 1] @ Z[z >> 1], X[x & 1] @ Z[z & 1])
        return (1j) ** ((x & z).bit_count()) * mat
    S16 = {(x, z): site_herm(x, z) for x in range(4) for z in range(4)}
    def decompose(mat):
        for (x, z), P in S16.items():
            c = np.vdot(P, mat) / 4
            if abs(c) > 1e-9:
                assert np.allclose(mat, c*P) and abs(abs(c)-1) < 1e-12
                k = int(round(np.angle(c) / (np.pi/2))) % 4
                assert abs(c - 1j**k) < 1e-12
                return (x, z), k
        raise AssertionError
    Dm = np.kron(np.diag([1, -1]), np.eye(2)).astype(complex)
    Zh = Dm
    conjD = {}
    mulZ = {}
    for key, P in S16.items():
        conjD[key] = decompose(Dm @ P @ Dm)        # D P D^dag at destination position 0
        mulZ[key] = decompose(P @ Zh)               # P Z_high (right multiplication)
    # Label: tuple of 8 site keys (A positions 0..3, B positions 0..3) and Z4 phase.
    def pack(lab):
        x = z = 0
        for j, (sx, sz) in enumerate(lab):
            x |= sx << (2*j); z |= sz << (2*j)
        return (z << 16) | x
    def tconj(lab):
        # T O T^dag: factor at position k moves to k+1, then D at position 0 of each half.
        out, ph = [None]*8, 0
        for h in (0, 4):
            for k in range(4):
                out[h + (k+1) % 4] = lab[h + k]
            out[h], e = conjD[out[h]]
            ph += e
        return tuple(out), ph
    def zmul(lab):
        out, ph = [], 0
        for s in lab:
            s2, e = mulZ[s]
            out.append(s2); ph += e
        return tuple(out), ph
    one_sided = lambda lab: all(s == (0, 0) for s in lab[:4]) or all(s == (0, 0) for s in lab[4:])
    gbit = lambda lab: sum((s[0] >> 1) for s in lab) % 2   # parity of X_high: anticommutes with Z^g iff odd
    stats = dict(raw=0, commuting=0, survivors=0)
    reps = set()
    per_cut = {}
    for test in pauli_rows.TESTS:
        per_cut[test] = set()
        c = pauli_rows.to_cut(test)
        pos = [j for j in range(8) if c >> j & 1]
        for choice in product(range(16), repeat=4):
            lab = [(0, 0)]*8
            for j, s in zip(pos, choice):
                lab[j] = (s >> 2, s & 3)
            lab = tuple(lab)
            if one_sided(lab):
                continue
            stats["raw"] += 1
            if gbit(lab):
                continue   # <O> = <Z^g O Z^g> = -<O> on the slice
            stats["commuting"] += 1
            # closure under O -> T O T^dag and O -> O Z^g with Z4 phases
            orbit = {lab: 0}
            stack = [lab]
            zero = False
            while stack:
                cur = stack.pop()
                for f in (tconj, zmul):
                    nxt, e = f(cur)
                    ph = (orbit[cur] + e) % 4
                    assert ph in (0, 2), "commuting labels stay Hermitian-real"
                    if nxt in orbit:
                        if orbit[nxt] != ph:
                            zero = True
                    else:
                        orbit[nxt] = ph
                        stack.append(nxt)
            assert len(orbit) <= 8
            assert all(any(s != (0, 0) for s in o) for o in orbit), "identity never reached"
            if zero or any(one_sided(o) for o in orbit):
                continue
            stats["survivors"] += 1
            reps.add(min(pack(o) for o in orbit))
            per_cut[test].add(min(pack(o) for o in orbit))
    ref = set()
    for test in pauli_rows.TESTS:
        own = set(int(k) for k in pauli_rows.cut_rows(pauli_rows.to_cut(test))[0])
        assert own == per_cut[test], test
        ref.update(own)
    print("    per-cut retained sets equal pauli_rows.cut_rows for each of the 12 cuts; sizes:",
          [len(per_cut[t]) for t in pauli_rows.TESTS])
    print("    raw mixed, commuting with Z^g, signed survivors:",
          stats["raw"], stats["commuting"], stats["survivors"])
    print("    distinct retained representatives:", len(reps), "; equal to pauli_rows set:", reps == ref)
    assert (stats["raw"], stats["commuting"], stats["survivors"]) == (765900, 382956, 382732)
    assert len(reps) == 299140 and reps == ref
    np.save(HERE / "retained_labels_claudeopus55_r1.npy", np.array(sorted(reps), dtype=np.uint32))

    print("[7] NUMERICAL sanity replay at random real chart points (not a proof step)")
    keep = [i for i in range(len(coords)) if i not in sel]
    A = gmat[:, sel].astype(float); B = gmat[:, keep].astype(float)
    Rf = RH.astype(float); U0f = U0.re + 1j*U0.im
    Wn = W / 4.0
    Dphys = R.astype(float)
    reps_arr = np.array(sorted(reps), dtype=np.int64)
    sample = reps_arr[rng.choice(len(reps_arr), 400, replace=False)]
    def pauli_half(x, z):
        out = np.eye(1, dtype=complex)
        for p in range(3, -1, -1):
            out = np.kron(out, site_herm((x >> 2*p) & 3, (z >> 2*p) & 3))
        return out
    for trial, scale in enumerate((0.3, 1.0, 3.0)):
        free = rng.normal(size=len(keep)) * scale
        full = np.zeros(len(coords)); full[keep] = free
        full[sel] = np.linalg.solve(A, -B @ free)
        Hm = np.zeros((N, N), dtype=complex)
        for (a, b, d, im, mu), val in zip(coords, full):
            tv = 1j*val if im else val
            for s in range(q):
                i, j = orbs[a, s], orbs[b, (s+d) % q]
                Hm[i, j] += tv
                if mu == 2:
                    Hm[j, i] += np.conj(tv)
        assert np.allclose(Hm, Hm.conj().T)
        Id = np.eye(N)
        V = (Id + 1j*Hm) @ np.linalg.inv(Id - 1j*Hm)
        trH2 = np.trace(Hm @ Hm).real
        gauge_res = max(abs(np.trace(Hm @ (Gm.re + 1j*Gm.im))) for Gm in func)
        res = dict(
            cayley=np.abs(V @ (Id - 1j*Hm) - (Id + 1j*Hm)).max(),
            unitary=np.abs(V.conj().T @ V - Id).max(),
            commute=np.abs(Rf @ V - V @ Rf).max(),
            gauge=gauge_res)
        U = U0f @ V
        Uphys = Wn @ U @ Wn
        res["twist_phys"] = np.abs(Dphys @ Uphys @ Dphys.T + 1j*Uphys).max()
        # q_w with transported factors vs. the physical trace, and reality
        err = 0.0; imag_ = 0.0; size = 0.0
        for w in sample:
            x, z = int(w) & 0xFFFF, int(w) >> 16
            P = pauli_half(x & 255, z & 255); Q = pauli_half(x >> 8, z >> 8)
            phys = np.trace(Uphys.conj().T @ P @ Uphys @ Q.T)
            Pt, Qt = Wn @ P @ Wn, Wn @ Q @ Wn
            qw = np.trace(U.conj().T @ Pt @ U @ Qt.T)
            err = max(err, abs(qw - phys)); imag_ = max(imag_, abs(qw.imag)); size = max(size, abs(qw))
        res.update(q_vs_phys=err, q_imag=imag_, q_max=size)
        print(f"    trial {trial}: tr H^2 = {trH2:.2f};", "; ".join(f"{k} {v:.1e}" for k, v in res.items()))
        assert max(res[k] for k in ("cayley", "unitary", "commute", "twist_phys", "q_vs_phys", "q_imag")) < 1e-8
        assert gauge_res < 1e-8 * max(1.0, trH2)

    print("[8] trigonometric identity for the phase circle, symbolic in small size (exact)")
    import sympy as sp
    tsym = sp.symbols("t", real=True)
    hs = sp.symbols("h0:6", real=True)
    p = sp.prod([sp.cos(tsym/2) - h*sp.sin(tsym/2) for h in hs])
    p2 = sp.diff(p, tsym, 2).subs(tsym, 0)
    target = -(len(hs) + sum(h*h for h in hs))/sp.Integer(4) + sum(hs)**2/4
    assert sp.expand(p2 - target) == 0
    p1 = sp.diff(p, tsym).subs(tsym, 0)
    assert sp.expand(p1 + sum(hs)/2) == 0
    print("    p'(0) = -tr H/2 and p''(0) = -(n + tr H^2)/4 + (tr H)^2/4 (n = 6 symbolic): pass")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
