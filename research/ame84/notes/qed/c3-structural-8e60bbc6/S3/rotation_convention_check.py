"""Check that complex_search.T is the operator realising the rotation rule S1.2 of plan.md.

A one-pair diagram: ket psi, bra phi, wire from ket port s to bra port sigma(s) with label l(s) in {0,1}
(label 1 = D).  Evaluation: sum over ket indices x of psi(x) * prod_s D(x_s)^{l(s)} * phi(y), y_{sigma(s)} = x_s.
Rotation of the ket by r: the wire at old port s is reattached at port pi^{-r}(s) and its label toggled by
e_r(s) = #{0 <= j < r : s in pi^j({0,1})} mod 2.  S1.2 asserts the value multiplies by mu^r when T psi = mu psi.
For the bra (phi with T phi = conj(mu) phi) the factor is conj(mu)^r.
Exact relation tested numerically to ~1e-15 on random sector vectors (it is a polynomial identity check).
"""
import numpy as np
import complex_search as cs

L = 'abcdefgh'
PI = cs.PI
PIINV = {v: k for k, v in PI.items()}


def pipow(s, r):
    for _ in range(r % 8):
        s = PI[s]
    return s


def pipow_inv(s, r):
    for _ in range(r % 8):
        s = PIINV[s]
    return s


def e_r(s, r):
    return sum(1 for j in range(r) if s in (pipow(0, j), pipow(1, j))) % 2


def evaluate(psi, phi, wires):
    # wires: list of (ket_port, bra_port, label)
    W = psi.copy()
    for (u, v, l) in wires:
        if l:
            shape = [1] * 8; shape[u] = 4
            W = W * cs.DV.reshape(shape)
    ket = ''.join(L)
    bra = [''] * 8
    for (u, v, l) in wires:
        bra[v] = L[u]
    return np.einsum(ket + ',' + ''.join(bra) + '->', W, phi)


def rotate_ket(wires, r):
    return [(pipow_inv(u, r), v, (l + e_r(u, r)) % 2) for (u, v, l) in wires]


def rotate_bra(wires, r):
    return [(u, pipow_inv(v, r), (l + e_r(v, r)) % 2) for (u, v, l) in wires]


rng = np.random.default_rng(7)
psi = cs.proj(rng.normal(size=(4,) * 8) + 1j * rng.normal(size=(4,) * 8), cs.MU)
phi = cs.proj(rng.normal(size=(4,) * 8) + 1j * rng.normal(size=(4,) * 8), np.conj(cs.MU))
worst = 0.0
for trial in range(20):
    sigma = rng.permutation(8)
    labels = rng.integers(0, 2, size=8)
    wires = [(s, int(sigma[s]), int(labels[s])) for s in range(8)]
    base = evaluate(psi, phi, wires)
    for r in range(8):
        a = evaluate(psi, phi, rotate_ket(wires, r))
        b = evaluate(psi, phi, rotate_bra(wires, r))
        worst = max(worst, abs(a - cs.MU ** r * base) / abs(base), abs(b - np.conj(cs.MU) ** r * base) / abs(base))
print('max relative deviation from S1.2 over 20 random wirings x 8 rotations x {ket,bra}:', worst)
