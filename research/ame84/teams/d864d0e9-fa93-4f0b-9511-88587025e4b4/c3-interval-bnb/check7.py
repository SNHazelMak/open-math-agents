"""Independent arb (python-flint) checker for 7-torus B&B leaves (torus7.py / bnb7_job.py).

Box (generation g, integer index i in Z^7): dim k has level l_k(g) = number of round-robin splits
of dim k among the first g splits, width w_k = HI / 2^{l_k}, HI = 1609/256 > 2 pi (dyadic), so the
box is prod_k [i_k w_k, (i_k+1) w_k] with exact dyadic endpoints.  With exact dyadic coefficients
(integers times 2^-36), a leaf is certified when for its recorded cut C one of
  (a) mean value:   F(t0) - sum_k |dF/dx_k (box ball)| r_k
  (b) Taylor 1:     F(t0) - sum_k |dF/dx_k(t0)| r_k - sum_h 2|c_h| rho_h^2 / 2
  (d) zeroth:      F(t0) - sum_h 2|c_h| min(2, rho_h)
  (c) Taylor 2:     F(t0) - sum_k r_k|g_k| - 1/2 sum_jk r_j r_k |H_jk(t0)| - sum_h 2|c_h| rho_h^3 / 6
is > 0 in arb (rho_h = sum_k r_k |m_hk|), all evaluated in ball arithmetic.
"""
from fractions import Fraction

import numpy as np
from flint import arb

HI_FR = Fraction(1609, 256)


def levels(g, d=7):
    return [(g - k + d - 1) // d if g > k else 0 for k in range(d)]


def cover_volume_ok(gens, idx, half_dims, d=7):
    """Exact volume of a family of round-robin dyadic boxes, as a fraction of the domain
    [0,HI/2]^{half_dims} x [0,HI]^{rest}; and index-range check.  Returns Fraction."""
    vol = Fraction(0)
    for g in np.unique(gens):
        sel = gens == g
        L = levels(int(g), d)
        n = int(sel.sum())
        vol += Fraction(n, 2 ** sum(L))
        top = np.array([2 ** l for l in L])
        top_dom = np.array([2 ** (l - 1) if k in half_dims else 2 ** l for k, l in enumerate(L)])
        assert (idx[sel] >= 0).all() and (idx[sel] < top_dom).all(), 'box outside domain'
        assert (top_dom >= 1).all() and (top >= 1).all()
    return vol * 2 ** len(half_dims)


def no_overlap(gens, idx, d=7):
    """Every pair of boxes is disjoint: no box has an ancestor (in the round-robin split tree) in the set."""
    present = set()
    for g, i in zip(gens.tolist(), idx.tolist()):
        present.add((g, tuple(i)))
    if len(present) != len(gens):
        return False
    for g, i in zip(gens.tolist(), idx.tolist()):
        cur = list(i)
        for gg in range(g - 1, -1, -1):
            k = gg % d  # split number gg+1 halved dim k = gg mod d
            cur[k] >>= 1
            if (gg, tuple(cur)) in present:
                return False
    return True


def leaf_lb(c0, mh, a_int, b_int, g, idx):
    """c0: exact arb constant; a_int, b_int: integer numerators (scale 2^-36) on the half set mh."""
    d = 7
    L = levels(g, d)
    w = [HI_FR / 2 ** l for l in L]
    mids = [arb(float((2 * int(i) + 1) * wk / 2)) for i, wk in zip(idx, w)]
    rads = [arb(float(wk / 2)) for wk in w]
    balls = [arb(float((2 * int(i) + 1) * wk / 2), float(wk / 2)) for i, wk in zip(idx, w)]
    s = arb(2) ** -36
    F0 = c0
    g0 = [arb(0)] * d
    gb = [arb(0)] * d
    H = [[arb(0)] * d for _ in range(d)]
    q0 = arb(0)
    q1 = arb(0)
    q3 = arb(0)
    for m, ai, bi in zip(mh, a_int, b_int):
        if ai == 0 and bi == 0:
            continue
        a = arb(int(ai)) * s * 2
        b = arb(int(bi)) * s * 2
        nz = [k for k in range(d) if m[k]]
        ph = sum((int(m[k]) * mids[k] for k in nz), arb(0))
        cs, sn = ph.cos(), ph.sin()
        F0 += a * cs - b * sn
        phb = sum((int(m[k]) * balls[k] for k in nz), arb(0))
        csb, snb = phb.cos(), phb.sin()
        for k in nz:
            g0[k] = g0[k] - int(m[k]) * (a * sn + b * cs)
            gb[k] = gb[k] - int(m[k]) * (a * snb + b * csb)
            for j in nz:
                H[j][k] = H[j][k] - int(m[j]) * int(m[k]) * (a * cs - b * sn)
        rho = sum((abs(int(m[k])) * rads[k] for k in nz), arb(0))
        ac = (a * a + b * b).sqrt()
        q0 += ac * (rho if rho < 2 else arb(2))
        q1 += ac * rho * rho / 2
        q3 += ac * rho * rho * rho / 6
    lb_a = F0
    lin = arb(0)
    for k in range(d):
        lb_a -= abs(gb[k]) * rads[k]
        lin += abs(g0[k]) * rads[k]
    lb_b = F0 - lin - q1
    quad = arb(0)
    for j in range(d):
        for k in range(d):
            quad += abs(H[j][k]) * rads[j] * rads[k]
    lb_c = F0 - lin - quad / 2 - q3
    lb_d = F0 - q0
    return max(float(lb_a.lower()), float(lb_b.lower()), float(lb_c.lower()), float(lb_d.lower()))


def exact_c0(re_int_z):
    return arb(int(re_int_z)) * arb(2) ** -36 - 1
