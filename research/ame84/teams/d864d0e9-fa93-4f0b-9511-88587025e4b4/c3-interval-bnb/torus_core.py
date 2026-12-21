"""Pauli-torus slices through the twelve exact graph witnesses, with exact Fourier data.

Slice.  phi is a graph witness of L3/transport_verify_r1.py (entries +-1, norm 256), in the
graph frame where its twist is T' = (P_A)_0 (P_B)_1 Pi with T' phi = -i phi.  T' differs from the
literal T = D_0 D_1 Pi by the on-site unitaries K_A^{(x)4} (x) K_B^{(x)4} (witnesses_claudeopus55_r1.py),
so all cut spectra and the C3 question are the same in this frame.  Generators are
G = g^{(x)4} on the A sites (0,4,2,6) with [g,P_A]=0, or on the B sites (1,3,7,5) with [g,P_B]=0,
g a nonidentity two-qubit Pauli.  They are commuting involutions commuting with T' and acting on one
half only, so
    psi(theta) = prod_k exp(i theta_k G_k) phi / 256
is a normalised vector of ker(T'+i) flat on the cycle cut 0246, i.e. a point of the C3 slice.
Since exp(i(theta+pi/2)G) = iG exp(i theta G) and iG is a product of on-site unitaries, every cut
error has period pi/2 in every theta_k.

Exact data.  psi(theta) = sum_chi e^{i chi.theta} phi_chi with phi_chi the joint eigencomponents.
2^d phi_chi has Gaussian-integer entries, so X_ab = Tr_{S^c}|phi_a><phi_b| and
K = tr(X_ab X_cd) are computed exactly in float64 for d <= 4 (all partial sums are integers
below 2^53; this is asserted).  Then
    F_C(theta) = e_C(theta)^2 = 256 tr rho_S^2 - 1 = sum_m c_m e^{i m.theta}
with dyadic c_m = Ksum_m 2^{-24-4d} - [m=0], m in {-4,-2,0,2,4}^d.
Cut errors are T'-invariant, so the twelve orbit representatives TESTS (plus the cycle cut,
identically 0) give all 35 balanced cuts; this is re-checked against engine.core.Problem.metrics.
"""
from itertools import combinations, product

import numpy as np

SHAPE = (4,) * 8
LABELS = (0, 4, 2, 6, 1, 3, 7, 5)
PI = [4, 3, 6, 7, 2, 1, 0, 5]
A_SITES = (0, 4, 2, 6)
B_SITES = (1, 3, 7, 5)
TESTS = ('0123', '0124', '0126', '0127', '0134', '0135', '0136',
         '0145', '0147', '0235', '0236', '0367')
E = ('0123', '0124', '0126', '0127', '0135', '0147', '0235', '0236')
I0 = E + ('0134', '0367')
I1 = E + ('0136', '0145')

# --- copied verbatim (logic) from notes/qed/twisted-44-nogo-96644ba6/L3/transport_verify_r1.py ---
SINGLES = {
    '0123': '000100010100110110010011011001',
    '0124': '101001011001110011001000101010',
    '0126': '101001011011000110101000101001',
    '0127': '000001100001010001110101101101',
    '0135': '010100110111101000110010111000',
    '0147': '101111011000000101101110011001',
    '0235': '011001001101000000101100000110',
    '0236': '101001011100110100000000111001',
}
PAIRS = {
    ('0134', '0145'): '01011022',
    ('0145', '0367'): '01010221',
    ('0134', '0136'): '01011220',
    ('0136', '0367'): '01010122',
}


def _times(a, b):
    p = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return p ^ (7 if p & 4 else 0)


def _matrix(code):
    v = list(map(int, code))
    a = [0] * 16
    for i, j in combinations(range(16), 2):
        x, p = divmod(i, 2)
        y, q = divmod(j, 2)
        if x == y:
            continue
        d = (y - x) % 4
        if len(v) == 8:
            if x // 4 != y // 4:
                w = v[4 + d]
            else:
                w = v[2 * (x // 4) + (d == 2)]
            coeff = _times(_times(1 << p, 1 << q), w) >> 1
        elif x // 4 != y // 4:
            coeff = v[14 + 4 * d + 2 * p + q]
        elif d == 2:
            coeff = v[7 * (x // 4) + 4 + p + q]
        else:
            coeff = v[7 * (x // 4) + (2 * p + q if d == 1 else 2 * q + p)]
        if coeff:
            a[i] |= 1 << j
            a[j] |= 1 << i
    return a


def _pi(x):
    return ((x & 0x3f3f) << 2) | ((x & 0xc0c0) >> 6)


def _rotate4(x):
    return x ^ _pi(x) ^ _pi(_pi(x)) ^ _pi(_pi(_pi(x)))


def _graph_phases(rows):
    q = bytearray(65536)
    for x in range(1, len(q)):
        y = x & (x - 1)
        i = (x ^ y).bit_length() - 1
        q[x] = q[y] ^ ((rows[i] & y).bit_count() & 1)
    return q


def _twist_v(rows, q, power=3):
    for ga, gb in product((1, 2, 3), repeat=2):
        g = ga | (gb << 8)
        ag = sum(((r & g).bit_count() % 2) << j for j, r in enumerate(rows))
        h = _rotate4(ag) & 0x0303
        t = ((g & h & 3).bit_count() % 2) + ((g & h & 0x300).bit_count() % 2)
        if t % 2 != power % 2:
            continue
        rhs = ag ^ h
        return next(x for x in range(65536) if x ^ _pi(x) == rhs)
    raise AssertionError('no twist')
# --- end of copied logic ---


def witness_names():
    return [c for c in SINGLES] + ['+'.join(p) for p in PAIRS]


def graph_vector(name):
    """Graph witness (int8 +-1, physical C order, axis j = site j), as in witnesses_claudeopus55_r1."""
    bits = SINGLES[name] if name in SINGLES else PAIRS[tuple(name.split('+'))]
    rows = _matrix(bits)
    q = _graph_phases(rows)
    v = _twist_v(rows, q, 3)
    x = np.arange(65536)
    par = np.array([bin(i).count('1') & 1 for i in range(65536)])
    amp = 1 - 2 * (np.frombuffer(bytes(q), np.uint8) ^ par[x & v]).astype(np.int64)
    idx = np.zeros(65536, dtype=np.int64)
    for k in range(8):
        idx += ((x >> (2 * k)) & 3) * 4 ** (7 - LABELS[k])
    psi = np.zeros(65536, dtype=np.int64)
    psi[idx] = amp
    return psi


I2 = np.eye(2, dtype=complex)
_ONE = [I2, np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]).astype(complex)]
_NAMES = 'IXYZ'
PAULIS = {_NAMES[a] + _NAMES[b]: np.kron(_ONE[a], _ONE[b]) for a in range(4) for b in range(4)}
del PAULIS['II']


def on_site(vec, P, s):
    t = np.tensordot(P, vec.reshape(SHAPE), axes=([1], [s]))
    return np.moveaxis(t, 0, s).reshape(-1)


def permute_only(vec):
    d = np.indices(SHAPE).reshape(8, -1)
    y = np.empty_like(d)
    for j in range(8):
        y[PI[j]] = d[j]
    out = np.zeros(vec.shape, dtype=complex)
    out[np.ravel_multi_index(y, SHAPE)] = vec
    return out


def T_graph(vec, PA, PB):
    return on_site(on_site(permute_only(vec), PA, 0), PB, 1)


def find_twist(phi):
    """Signed Paulis (P_A, P_B) with (P_A)_0 (P_B)_1 Pi phi = -i phi (exact Gaussian-integer test)."""
    pp = permute_only(phi.astype(complex))
    for (na, PA), (nb, PB), sa, sb in product(PAULIS.items(), PAULIS.items(), (1, -1), (1, -1)):
        if sa == -1 and sb == -1:
            continue
        out = on_site(on_site(pp, sa * PA, 0), sb * PB, 1)
        if np.array_equal(out, -1j * phi):
            return sa * PA, sb * PB, (na, sa, nb, sb)
    raise AssertionError('no literal twist')


def generators(PA, PB):
    """All 14 admissible generators: ('A', g) with [g,P_A]=0 and ('B', g) with [g,P_B]=0."""
    out = []
    for side, P in (('A', PA), ('B', PB)):
        for n, g in PAULIS.items():
            if np.array_equal(g @ P, P @ g):
                out.append(side + n)
    return out


def apply_gen(vec, gen):
    sites = A_SITES if gen[0] == 'A' else B_SITES
    g = PAULIS[gen[1:]]
    for s in sites:
        vec = on_site(vec, g, s)
    return vec


def components(phi, gens):
    """2^d phi_chi, chi index bit k set <=> chi_k = -1.  Gaussian-integer entries (asserted)."""
    comps = [phi.astype(complex)]
    for gen in gens:
        new = []
        for v in comps:
            gv = apply_gen(v, gen)
            new.append(v + gv)
            new.append(v - gv)
        comps = new
    # reorder: after the loop, index bits are in order (gen0 = most significant); make gen k = bit k
    d = len(gens)
    n = 2 ** d
    arr = np.empty((n, 65536), complex)
    for i in range(n):
        j = int(format(i, f'0{d}b')[::-1], 2) if d else 0
        arr[j] = comps[i]
    assert np.array_equal(np.rint(arr.real), arr.real) and np.array_equal(np.rint(arr.imag), arr.imag)
    return arr


def chis(d):
    return np.array([[(-1) ** ((i >> k) & 1) for k in range(d)] for i in range(2 ** d)], dtype=np.int64)


def cut_perm(c):
    C = [int(ch) for ch in c]
    return C + [j for j in range(8) if j not in C]


def fourier_coeffs(comps, d, cuts=TESTS):
    """Exact integer numerators Ksum[cut, m] (real, imag as int64); c_m = Ksum 2^{-24-4d} - [m=0]."""
    n = 2 ** d
    ch = chis(d)
    pair_f = (ch[:, None, :] - ch[None, :, :]).reshape(n * n, d)  # frequency of X_ab
    nm = 5 ** d
    ptr = np.zeros((n * n, n * n), dtype=np.int64)
    fsum = pair_f[:, None, :] + pair_f[None, :, :]
    for k in range(d):
        ptr = ptr * 5 + (fsum[:, :, k] // 2 + 2)
    ptr = ptr.ravel()
    re_out = np.zeros((len(cuts), nm), dtype=np.int64)
    im_out = np.zeros((len(cuts), nm), dtype=np.int64)
    for ci, c in enumerate(cuts):
        M = comps.reshape((n,) + SHAPE).transpose([0] + [1 + j for j in cut_perm(c)]).reshape(n * 256, 256)
        Xbig = M @ M.conj().T
        X = Xbig.reshape(n, 256, n, 256).transpose(0, 2, 1, 3).reshape(n * n, 256, 256)
        assert np.abs(X).max() < 2 ** 40
        Xs = X.reshape(n * n, 65536)
        Y = X.transpose(0, 2, 1).reshape(n * n, 65536)
        K = Xs @ Y.T
        Kr, Ki = np.rint(K.real), np.rint(K.imag)
        assert np.abs(K).max() < 2 ** 52
        assert np.array_equal(Kr, K.real) and np.array_equal(Ki, K.imag), 'inexact K'
        np.add.at(re_out[ci], ptr, Kr.astype(np.int64).ravel())
        np.add.at(im_out[ci], ptr, Ki.astype(np.int64).ravel())
    return re_out, im_out


def mvectors(d):
    return np.array(list(product((-4, -2, 0, 2, 4), repeat=d)), dtype=np.int64).reshape(5 ** d, d)


def float_coeffs(re_i, im_i, d):
    s = 2.0 ** (-24 - 4 * d)
    c = re_i.astype(float) * s + 1j * im_i.astype(float) * s
    c[:, (5 ** d - 1) // 2] -= 1.0  # m = 0 sits at the centre of the lattice
    return c


def eval_F(c, mv, theta):
    """F_C(theta) for theta of shape (B, d); returns (B, ncut)."""
    E = np.exp(1j * (np.atleast_2d(theta) @ mv.T))
    return (E @ c.T).real


def state(phi, gens, theta):
    v = phi.astype(complex) / 256.0
    for g, t in zip(gens, theta):
        v = np.cos(t) * v + 1j * np.sin(t) * apply_gen(v, g)
    return v.reshape(SHAPE)
