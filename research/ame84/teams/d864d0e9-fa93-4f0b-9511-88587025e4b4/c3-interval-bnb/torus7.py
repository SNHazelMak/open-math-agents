"""A-character phase 7-tori through the twelve graph witnesses, with exact Fourier data.

Slice.  In the graph frame of a witness phi (torus_core.py) the seven A-side generators
G = g^{(x)4} ([g,P_A]=0, g != II) together with 1 form an abelian group of order 8 (products of
g^{(x)4} pick up a phase w^4 = 1).  Three independent ones G_0,G_1,G_2 split phi = sum_chi phi_chi
into its 8 joint eigencomponents (chi index bit k set <=> chi_k = -1).  The phase torus
    psi(alpha) = sum_chi e^{i alpha_chi} phi_chi / 256,   alpha_0 = 0, alpha in T^7,
is the image of phi under the unitary f(G_0,G_1,G_2) that acts on the A half only and commutes with
T'.  So psi(alpha) is a normalised vector of ker(T'+i) and is flat on the cycle cut, i.e. a point of
the C3 slice.  It contains every Pauli 3-torus of session 1 built from A generators
(alpha_chi = chi.theta).

Exact symmetry.  alpha -> alpha + (pi/2) chi_k multiplies psi by the on-site unitary iG_k, and a
global phase is irrelevant.  Normalising alpha_0 = 0, the k-th shift adds -pi to alpha_j for exactly
the j with bit k set.  Coordinates are x = (alpha_1..alpha_7) (dim j <-> alpha_{j+1}); dims 0, 1, 3
(alpha_1, alpha_2, alpha_4) are each moved by exactly one of the three shifts.  Every cut error is
therefore determined by its values on  D = [0,pi]^3 (dims 0,1,3) x [0,2 pi]^4  (dims 2,4,5,6).

Exact data.  F_C = e_C^2 = 256 tr rho_S^2 - 1 = sum_m c_m e^{i m.x}, m = e_a - e_b + e_c - e_d
(coordinate 0 dropped), c_m = Ksum_m 2^{-36} - [m=0], Ksum integer (asserted exact in float64).
Real form used everywhere:  F = c_0 + sum_{m in H} 2 (a_m cos(m.x) - b_m sin(m.x)), H a half-space.
"""
from itertools import product

import numpy as np

import torus_core as tc

D7 = 7
NCHI = 8


def pauli_mul_label(g, h):
    """Label of g*h up to phase for two-qubit Pauli labels."""
    tab = {('I', x): x for x in 'IXYZ'}
    tab.update({(x, 'I'): x for x in 'IXYZ'})
    tab.update({(x, x): 'I' for x in 'XYZ'})
    tab.update({('X', 'Y'): 'Z', ('Y', 'X'): 'Z', ('Y', 'Z'): 'X', ('Z', 'Y'): 'X', ('X', 'Z'): 'Y', ('Z', 'X'): 'Y'})
    return tab[(g[0], h[0])] + tab[(g[1], h[1])]


def a_generators(phi):
    PA, PB, lab = tc.find_twist(phi)
    agens = [g for g in tc.generators(PA, PB) if g[0] == 'A']
    assert len(agens) == 7
    g0, g1 = agens[0], agens[1]
    p01 = 'A' + pauli_mul_label(g0[1:], g1[1:])
    g2 = next(g for g in agens if g not in (g0, g1, p01))
    gens = (g0, g1, g2)
    span = {'AII'}
    for g in gens:
        span |= {('A' + pauli_mul_label(s[1:], g[1:])) for s in span}
    assert span == set(agens) | {'AII'}, 'A generators do not form Z2^3'
    return gens, lab


def freq_table():
    """Pair index p = a*8+b; quad (p,q) -> frequency e_a - e_b + e_c - e_d (dims 1..7)."""
    E = np.eye(NCHI, dtype=np.int64)
    pf = (E[:, None, :] - E[None, :, :]).reshape(64, NCHI)
    fs = (pf[:, None, :] + pf[None, :, :]).reshape(64 * 64, NCHI)[:, 1:]
    mv, inv = np.unique(fs, axis=0, return_inverse=True)
    return mv, inv.ravel()


def exact_coeffs(phi, gens, cuts=tc.TESTS):
    comps = tc.components(phi, list(gens))  # (8, 65536), Gaussian integers, = 8 phi_chi
    mv, inv = freq_table()
    nm = len(mv)
    re_out = np.zeros((len(cuts), nm), np.int64)
    im_out = np.zeros((len(cuts), nm), np.int64)
    for ci, c in enumerate(cuts):
        M = comps.reshape((NCHI,) + tc.SHAPE).transpose([0] + [1 + j for j in tc.cut_perm(c)]).reshape(NCHI * 256, 256)
        Xbig = M @ M.conj().T
        X = Xbig.reshape(NCHI, 256, NCHI, 256).transpose(0, 2, 1, 3).reshape(64, 256, 256)
        assert np.abs(X).max() < 2 ** 40
        K = X.reshape(64, 65536) @ X.transpose(0, 2, 1).reshape(64, 65536).T
        Kr, Ki = np.rint(K.real), np.rint(K.imag)
        assert np.abs(K).max() < 2 ** 52
        assert np.array_equal(Kr, K.real) and np.array_equal(Ki, K.imag), 'inexact K'
        np.add.at(re_out[ci], inv, Kr.astype(np.int64).ravel())
        np.add.at(im_out[ci], inv, Ki.astype(np.int64).ravel())
    return comps, mv, re_out, im_out


def half_coeffs(mv, re_i, im_i):
    """Real half-form: returns (c0, mh, A, B) with F = c0 + sum_h 2(A cos - B sin)(mh.x); float64.
    Also returns exact integer arrays for the checker."""
    z = int(np.where((mv == 0).all(1))[0][0])
    key = [tuple(m) for m in mv]
    pos = {k: i for i, k in enumerate(key)}
    half = [i for i, m in enumerate(key) if m > tuple(-x for x in m)]
    for i in half:
        j = pos[tuple(-x for x in key[i])]
        assert np.array_equal(re_i[:, i], re_i[:, j]) and np.array_equal(im_i[:, i], -im_i[:, j]), 'not Hermitian'
    assert not im_i[:, z].any()
    s = 2.0 ** -36
    c0 = re_i[:, z].astype(float) * s - 1.0
    mh = mv[half]
    A = re_i[:, half].astype(float) * s
    B = im_i[:, half].astype(float) * s
    return c0, mh, A, B, z, np.array(half)


def eval_F(c0, mh, A, B, x):
    ph = np.atleast_2d(x) @ mh.T
    return c0[None, :] + 2 * (np.cos(ph) @ A.T - np.sin(ph) @ B.T)


def state(comps, alpha7):
    ph = np.concatenate([[0.0], np.asarray(alpha7, float)])
    v = (np.exp(1j * ph)[:, None] * comps).sum(0) / 2048.0
    return v.reshape(tc.SHAPE)


def shift_vectors():
    out = []
    for k in range(3):
        out.append(np.array([-np.pi if (j >> k) & 1 else 0.0 for j in range(1, 8)]))
    return out
