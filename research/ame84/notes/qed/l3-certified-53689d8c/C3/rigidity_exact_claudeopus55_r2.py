"""COMPUTER-ASSISTED EXACT infinitesimal rigidity of the twelve graph witnesses (C3, round 2).

Everything is done in the graph frame of each witness phi, with integer / Gaussian-integer
arithmetic only (Python ints, numpy int64 with explicit range control); floating point is used
nowhere.  Conventions (those of ../../twisted-44-nogo-96644ba6/L3/transport_verify_r1.py):
16 qubits, cycle position k in 0..7 holds physical site LABELS[k]; qubit 2k = low bit,
qubit 2k+1 = high bit of that site.  Positions 0..3 (bits 0..7) form the half A=(0,4,2,6),
positions 4..7 (bits 8..15) form B=(1,3,7,5).  phi(x) = (-1)^(q(x) + v.x), q the graph form.
Pauli operators are X^a Z^b (a,b 16-bit masks), (X^a f)(y) = f(y^a), (Z^b f)(y) = (-1)^(b.y) f(y).

Steps (each asserted):
 1. find all signed Paulis L supported on the qubits of positions 0 and 4 with L Pi phi = -i phi,
    Pi|x> = |pi(x)> (pi of transport_verify, content of position k moves to k+1 in each cycle);
    L is Hermitian and its two site factors are non-identity, so (L Pi) is conjugate to the
    literal T = D_0 D_1 Pi by an on-site unitary repeated within each half (as in
    witnesses_claudeopus55_r1.py).  T' := L Pi, T'_A := L_A Pi_A.
 2. a real basis of the Hermitian commutant of T'_A on A: sums over T'_A-conjugation orbits of
    Hermitian Paulis on A with trivial accumulated sign.  Asserted: exactly 8192 of them.
    The slice tangent at phi is {i H phi : H in that commutant} (injective since phi is flat on A|B).
 3. for every cut side S used, the linearised flatness equations delta<Qhat> = 0 for all Hermitian
    Paulis Qhat supported on S, along delta psi = i H phi.  For a stabilizer state each pair
    (Pauli term of H, S) gives at most one nonzero row, computed in closed form; S flat <=> the
    restriction of the stabilizer group to the complement of S is a bijection (asserted).
    Closed form cross-checked against dense Gaussian-integer evaluation for random (H, Qhat).
 4. every nonzero row has exactly one nonzero entry (+-2) (asserted; proved in the write-up), so
    rank_Q J = number of classes hit by some row; no elimination is needed.
 5. the 15 gauge generators (repeated on-site u(2)+u(2) commuting with the twist factor: 8 on A
    including the identity, 7 on B transported to A through the stabiliser) are written in
    step-2 coordinates, checked to be exact class combinations supported on unhit classes, and
    of rank 15 (mod p = 2^31-1, hence over Q); the dense tangent vectors i K phi also have real
    rank 15 mod p.  If exactly 15 classes are unhit, ker J = gauge tangent exactly.
 6. inclusion-minimal orbit subsets whose hit sets cover all 8177 non-gauge classes, and the
    I0 / I1 parts of the satisfied orbits.

usage: python rigidity_exact_claudeopus55_r2.py [witness ...]
"""
import random
import sys
import time
from itertools import product
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
L3 = HERE.parents[1] / "twisted-44-nogo-96644ba6" / "L3"
sys.path.insert(0, str(L3))
import transport_verify_r1 as tv  # noqa: E402

LABELS = tv.LABELS
TESTS = tv.TESTS
P = 2 ** 31 - 1
N = 1 << 16
POPC = np.array([bin(i).count("1") & 1 for i in range(N)], dtype=np.int64)


def par(x):
    return x.bit_count() & 1


def cut_mask(label):
    """Qubit mask of the cut side given by a physical-site label like '0127'."""
    m = 0
    for ch in label:
        k = LABELS.index(int(ch))
        m |= 3 << (2 * k)
    return m


def setup(bits):
    rows = tv.matrix(bits)
    q = tv.graph_phases(rows)
    ga, gb, hA, hB, v, adj = tv.twist(rows, q, 3)
    gam = [0] * N  # Gamma u for every u
    for u in range(1, N):
        low = u & -u
        i = low.bit_length() - 1
        gam[u] = gam[u ^ low] ^ rows[i]
    qa = np.frombuffer(bytes(q), np.uint8).astype(np.int64)
    xs = np.arange(N, dtype=np.int64)
    phi = 1 - 2 * ((qa ^ POPC[xs & v]) & 1)  # +-1 integers
    return rows, q, v, gam, phi


# ---------- dense exact Pauli action (Gaussian integers as pairs of int64 arrays) ----------
XS = np.arange(N, dtype=np.int64)


def pauli_apply(a, b, re, im):
    """(X^a Z^b f)(y) = (-1)^(b.(y^a)) f(y^a)."""
    idx = XS ^ a
    s = 1 - 2 * POPC[idx & b]
    return s * re[idx], s * im[idx]


def pi_apply(re, im):
    out_r = np.zeros_like(re)
    out_i = np.zeros_like(im)
    tgt = np.array([tv.pi(x) for x in range(N)], dtype=np.int64)
    out_r[tgt] = re
    out_i[tgt] = im
    return out_r, out_i


PI_TGT = np.array([tv.pi(x) for x in range(N)], dtype=np.int64)


def times_phase(k, re, im):
    """multiply by i^k."""
    k %= 4
    if k == 0:
        return re, im
    if k == 1:
        return -im, re
    if k == 2:
        return -re, -im
    return im, -re


def find_twists(phi):
    """All (a, b, k) with i^k X^a Z^b Pi phi = -i phi, a,b on qubits {0,1,8,9}."""
    pr = np.zeros(N, np.int64)
    pr[PI_TGT] = phi
    pim = np.zeros(N, np.int64)
    sup = [0, 1, 8, 9]
    found = []
    for abits in product((0, 1), repeat=4):
        a = sum(bt << s for bt, s in zip(abits, sup))
        for bbits in product((0, 1), repeat=4):
            b = sum(bt << s for bt, s in zip(bbits, sup))
            r, i_ = pauli_apply(a, b, pr, pim)
            for k in range(4):
                rr, ii = times_phase(k, r, i_)
                if np.array_equal(rr, 0 * phi) and np.array_equal(ii, -phi):
                    found.append((a, b, k))
    return found


def herm_phase(a, b):
    """X^a Z^b times i^herm_phase is Hermitian."""
    return (a & b).bit_count() % 4


# ---------- commutant basis on A ----------
def pi_bits(x):
    return tv.pi(x)


def commutant_basis(La, Lb):
    """Orbit sums of Hermitian Paulis on A (bits 0..7) under conjugation by L_A Pi_A.
    Returns list of classes; each class is a list of (a, b, c) meaning c * X^a Z^b with c a power
    of i given as exponent (Gaussian unit), so that sum_c c X^a Z^b is Hermitian."""
    seen = set()
    classes = []
    killed = 0
    for a0 in range(256):
        for b0 in range(256):
            if (a0, b0) in seen:
                continue
            orb = []
            a, b, sgn = a0, b0, 0  # sgn exponent of -1
            while True:
                orb.append((a, b, sgn))
                seen.add((a, b))
                a2, b2 = pi_bits(a), pi_bits(b)
                # L X^a2 Z^b2 L^-1 = (-1)^(La.b2 + Lb.a2) X^a2 Z^b2
                s2 = sgn + par(La & b2) + par(Lb & a2)
                a, b, sgn = a2, b2, s2 % 2
                if (a, b) == (a0, b0):
                    break
            if sgn % 2 == 1:
                killed += 1
                continue
            classes.append([(x, z, (herm_phase(x, z) + 2 * s) % 4) for (x, z, s) in orb])
    return classes, killed


def gauss_mul(k, z):
    """i^k * z for Python complex-int pair z=(re,im)."""
    re, im = z
    for _ in range(k % 4):
        re, im = -im, re
    return re, im


def build_J(classes, gam, q, v, masks):
    """Sparse exact Jacobian.  Rows keyed by (x, z) of X^x Z^z (Hermitian version is the row).
    masks: list of cut-side qubit masks (one per orbit used).  Returns dict per mask:
    {row_key: {col: value}}."""
    qint = q
    tables = []
    for m in masks:
        tab = {}
        cm = 0xFFFF & ~m
        for u in range(N):
            key = (u & cm, gam[u] & cm)
            tab[key] = u
        assert len(tab) == N, "cut not flat for this witness"
        tables.append((m, cm, tab))
    out = []
    for (m, cm, tab) in tables:
        rowsd = {}
        for col, cl in enumerate(classes):
            for (a, b, ck) in cl:
                u = tab[(a & cm, b & cm)]
                x, z = a ^ u, b ^ gam[u]
                assert (x | z) & cm == 0
                # contribution i^(1+|x^z|) c [(-1)^(z.a) - (-1)^(b.x)] (-1)^(q(u)+v.u)
                diff = (1 - 2 * par(z & a)) - (1 - 2 * par(b & x))
                if diff == 0:
                    continue
                sg = (1 - 2 * ((qint[u] + par(v & u)) & 1)) * diff
                re, im = gauss_mul(1 + herm_phase(x, z) + ck, (sg, 0))
                assert im == 0, "non-real Jacobian entry"
                d = rowsd.setdefault((x, z), {})
                d[col] = d.get(col, 0) + re
        out.append(rowsd)
    return out


def dense_check(classes, phi, masks, J, ntests=6, seed=0):
    """Cross-check closed form against dense evaluation:
    delta<Qhat> = <phi| Qhat (i H) phi> + c.c. (unnormalised, divided by |phi|^2 = 2^16)."""
    rng = random.Random(seed)
    zero = np.zeros(N, np.int64)
    for _ in range(ntests):
        col = rng.randrange(len(classes))
        Hr, Hi = zero.copy(), zero.copy()
        for (a, b, ck) in classes[col]:
            r, i_ = pauli_apply(a, b, phi, zero)
            r, i_ = times_phase(ck, r, i_)
            Hr += r
            Hi += i_
        dr, di = times_phase(1, Hr, Hi)  # i H phi
        mi = rng.randrange(len(masks))
        rowsd = J[mi]
        keys = [k for k in rowsd if col in rowsd[k]]
        # also a random Pauli on S with (probably) zero entry
        m = masks[mi]
        sub = [i for i in range(16) if m >> i & 1]
        rx = sum(rng.randint(0, 1) << i for i in sub)
        rz = sum(rng.randint(0, 1) << i for i in sub)
        for (x, z) in keys[:3] + [(rx, rz)]:
            qr, qi = pauli_apply(x, z, dr, di)
            qr, qi = times_phase(herm_phase(x, z), qr, qi)
            # <phi| Qhat delta> = sum phi * (Qhat delta); real part times 2
            val2 = 2 * int(np.dot(phi, qr))
            assert val2 % N == 0
            got = val2 // N
            exp = rowsd.get((x, z), {}).get(col, 0)
            assert got == exp, (got, exp)
    return True


def rank_mod_p(G):
    A = np.array(G, dtype=np.int64) % P
    n, mcols = A.shape
    r = 0
    for c in range(mcols):
        if r == n:
            break
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0:
            continue
        piv = r + nz[0]
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), P - 2, P)
        A[r, c:] = (A[r, c:] * inv) % P
        col = A[r + 1:, c].copy()
        nzr = np.nonzero(col)[0]
        if nzr.size:
            rows_ = r + 1 + nzr
            # products < 2^62: do in two halves to stay exact in int64
            rowv = A[r, c:]
            hi, lo = rowv >> 16, rowv & 0xFFFF
            f = col[nzr][:, None]
            t = ((f * hi) % P) * 65536 % P + (f * lo) % P
            A[rows_, c:] = (A[rows_, c:] - t) % P
        r += 1
    return r


def b_gauge_coords(classes, gam, q, v, Ma, Mb):
    """Step-2 coordinates of the B-side gauge generators sum_{s in B} h^(s), transferred to A:
    X^a Z^b phi = lam_u (-1)^(b.u) X^(a^u) Z^(b^Gamma u) phi, with the unique stabiliser element
    X^u Z^(Gamma u) whose B part equals (a,b) (cut 0246 is flat).  Returns real coordinate vectors
    as dicts {col: int}, after checking that the transferred operator is exactly a real
    combination of whole class elements."""
    index = {}
    for col, cl in enumerate(classes):
        for (a, b, ck) in cl:
            index[(a, b)] = (col, ck)
    tab = {}
    for u in range(N):
        tab[(u & 0xFF00, gam[u] & 0xFF00)] = u
    assert len(tab) == N
    lx, lz = (Ma >> 8) & 3, (Mb >> 8) & 3
    out = []
    for hx in range(4):
        for hz in range(4):
            if (hx, hz) == (0, 0) or (par(lx & hz) + par(lz & hx)) % 2:
                continue
            terms = {}
            for k in range(4):
                sh = 8 + 2 * k
                a, b = hx << sh, hz << sh
                u = tab[(a, b)]
                lam = 1 - 2 * ((q[u] + par(v & u)) & 1)
                sgn = lam * (1 - 2 * par(b & u))
                a2, b2 = a ^ u, b ^ gam[u]
                assert (a2 | b2) & 0xFF00 == 0
                # coefficient i^herm(a,b) * sgn on X^a2 Z^b2
                re, im = gauss_mul(herm_phase(a, b), (sgn, 0))
                old = terms.get((a2, b2), (0, 0))
                terms[(a2, b2)] = (old[0] + re, old[1] + im)
            coords = {}
            for (a2, b2), z in terms.items():
                if z == (0, 0):
                    continue
                col, ck = index[(a2, b2)]
                # z = x * i^ck with x real
                re, im = gauss_mul(-ck, z)
                assert im == 0
                if col in coords:
                    assert coords[col] == re
                coords[col] = re
            # every term of each involved class must be matched with the same real factor
            for col, x in coords.items():
                for (a, b, ck) in classes[col]:
                    re, im = gauss_mul(ck, (x, 0))
                    assert terms.get((a, b), (0, 0)) == (re, im), "transfer is not a class combination"
            assert sum(len(classes[c]) for c in coords) == sum(1 for z in terms.values() if z != (0, 0))
            out.append(coords)
    return out


def gauge_vectors(phi, La, Lb, Ma, Mb):
    """Dense tangent vectors i * sum_{sites s in half} h^(s) phi for Hermitian 2-qubit Paulis h
    commuting with the twist factor of that half (8 per half, identity included)."""
    zero = np.zeros(N, np.int64)
    vecs = []
    for half, (La_, Lb_, base) in (("A", (La, Lb, 0)), ("B", (Ma, Mb, 8))):
        lx = (La_ >> base) & 3
        lz = (Lb_ >> base) & 3
        for hx in range(4):
            for hz in range(4):
                if (par(lx & hz) + par(lz & hx)) % 2:
                    continue  # anticommutes with the twist Pauli
                Hr, Hi = zero.copy(), zero.copy()
                for k in range(4):
                    sh = base + 2 * k
                    a, b = hx << sh, hz << sh
                    r, i_ = pauli_apply(a, b, phi, zero)
                    r, i_ = times_phase(herm_phase(a, b), r, i_)
                    Hr += r
                    Hi += i_
                vecs.append(times_phase(1, Hr, Hi))
    return vecs


def real_rank_mod_p(vecs):
    M = np.array([np.concatenate([r, i_]) for (r, i_) in vecs], dtype=np.int64)
    # keep only nonzero columns, then rank of the small Gram-free matrix by elimination
    nzc = np.nonzero(np.any(M != 0, axis=0))[0]
    return rank_mod_p(M[:, nzc])


def a_gauge_coords(classes, La, Lb):
    """Step-2 coordinates of the A-side gauge generators (weight-one orbit sums)."""
    index = {}
    for col, cl in enumerate(classes):
        for (a, b, ck) in cl:
            index[(a, b)] = (col, ck)
    vecs = []
    lx, lz = La & 3, Lb & 3
    for hx in range(4):
        for hz in range(4):
            if (par(lx & hz) + par(lz & hx)) % 2:
                continue
            a, b = hx, hz
            if a == 0 and b == 0:
                continue  # identity is not a Pauli on A in our classes (it is: (0,0)); handle below
            col, ck = index[(a, b)]
            # class element = sum over sites of i^ck-weighted terms; ck == herm phase (sign +1)
            assert ck == herm_phase(a, b), "unexpected sign on gauge orbit"
            vecs.append(col)
    col0, _ = index[(0, 0)]
    vecs.append(col0)
    return vecs


I0 = ("0123", "0124", "0126", "0127", "0135", "0147", "0235", "0236", "0134", "0367")
I1 = ("0123", "0124", "0126", "0127", "0135", "0147", "0235", "0236", "0136", "0145")


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    cases = {(c,): b for c, b in tv.SINGLES.items()} | tv.PAIRS
    if args:
        cases = {k: v for k, v in cases.items() if "+".join(k) in args}
    summary = {}
    for bad, bits in cases.items():
        t0 = time.time()
        rows, q, v, gam, phi = setup(bits)
        tw = find_twists(phi)
        assert tw, "no twist"
        a, b, k = tw[0]
        assert (k - herm_phase(a, b)) % 2 == 0, "twist Pauli not Hermitian up to sign"
        assert (a | b) & 0x0003 and (a | b) & 0x0300
        La, Lb = a & 0xFF, b & 0xFF
        Ma, Mb = a & 0xFF00, b & 0xFF00
        classes, killed = commutant_basis(La, Lb)
        assert len(classes) == 8192, len(classes)
        satisfied = [t for t in TESTS if t not in bad]
        names = ["0246"] + satisfied
        masks = [cut_mask(t) for t in names]
        J = build_J(classes, gam, q, v, masks)
        dense_check(classes, phi, masks, J)
        hit = {}
        nrows = 0
        for nm, rowsd in zip(names, J):
            h = set()
            for (x, z), d in rowsd.items():
                nz = [c for c, val in d.items() if val]
                assert len(nz) <= 1, "row with two nonzero entries"
                if nz:
                    assert abs(d[nz[0]]) == 2
                    assert ((x | z) & 0xFF00) and ((x | z) & 0x00FF), "nonzero A-only/B-only row"
                    h.add(nz[0])
                    nrows += 1
            hit[nm] = h
        assert not hit["0246"]
        covered = set().union(*(hit[t] for t in satisfied))
        unhit = sorted(set(range(8192)) - covered)
        acols = a_gauge_coords(classes, La, Lb)
        bvecs = b_gauge_coords(classes, gam, q, v, Ma, Mb)
        K = [{c: 1} for c in acols] + bvecs
        support = set(acols) | {c for kv in bvecs for c in kv}
        assert support <= set(unhit), "a gauge vector meets a hit class"
        KU = np.array([[kv.get(c, 0) for c in unhit] for kv in K], dtype=np.int64)
        krank = rank_mod_p(KU)
        gv = gauge_vectors(phi, La, Lb, Ma, Mb)
        g_rank = real_rank_mod_p(gv)
        rigid = len(unhit) == 15 and krank == 15
        print(f"witness failing {','.join(bad)}: twist (a,b,k)=({a:#06x},{b:#06x},{k}) [{len(tw)} found]; "
              f"commutant basis 8192 (sign-killed orbits {killed}); dense cross-check OK; "
              f"nonzero rows {nrows}, each with one entry +-2; hit classes {len(covered)}; unhit {len(unhit)}; "
              f"gauge vectors (8 A + 7 B) exactly supported on unhit classes, rank {krank} "
              f"(dense gauge rank mod p {g_rank}) => rank J = {len(covered)}, ker J = "
              f"{'gauge tangent: RIGID' if rigid else 'LARGER than gauge'}  [{time.time()-t0:.0f}s]", flush=True)
        # per-orbit data and inclusion-minimal rigid subsets of the satisfied orbits
        need = covered
        private = {t: len(hit[t] - set().union(*(hit[s] for s in satisfied if s != t))) for t in satisfied}
        print("   |hit| per orbit:", {t: len(hit[t]) for t in satisfied})
        print("   classes hit by that orbit only:", private)
        bits_of = {t: sum(1 << c for c in hit[t]) for t in satisfied}
        full = sum(1 << c for c in need)
        mins = []
        for r in range(1, len(satisfied) + 1):
            for sub in __import__("itertools").combinations(satisfied, r):
                if any(set(m) <= set(sub) for m in mins):
                    continue
                acc = 0
                for t in sub:
                    acc |= bits_of[t]
                if acc == full:
                    mins.append(sub)
        print(f"   inclusion-minimal rigid orbit subsets ({len(mins)}):",
              "; ".join("+".join(m) for m in mins), flush=True)
        for nm, I in (("I0", I0), ("I1", I1)):
            sel = [t for t in satisfied if t in I]
            acc = set().union(*(hit[t] for t in sel))
            print(f"   {nm} part {sel}: unhit {8192 - len(acc)} -> "
                  f"{'rigid' if len(acc) == len(need) else 'not rigid'}", flush=True)
        summary["+".join(bad)] = (len(covered), len(unhit), rigid)
    print("SUMMARY (witness: hit, unhit, rigid):", summary)
    assert all(s[2] for s in summary.values())
    print("PASS: every witness is infinitesimally rigid (modulo the 15-dim gauge) for the orbits it satisfies")


if __name__ == "__main__":
    main()
