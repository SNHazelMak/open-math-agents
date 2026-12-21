"""Referee falsification probes for C1 (numerical, double precision; run with python -B).

These are sanity checks of conventions, not proofs:
  1. physical R built from scratch; random slice unitary U = Hd U0 V Hd has RUR^-1 = -iU;
  2. the bilinear Cayley equation in orbit coordinates v_abd;
  3. q_w in the Hadamard basis equals +-256 times the literal physical expectation;
  4. sampled original L2 tests: signed-orbit moduli agree, killed tests vanish,
     and surviving tests have their least orbit label in the retained set W;
  5. the 15 gauge rows are exactly the first variations -tr(HG)/2 of log|det(I+V)|
     under the left/right collective on-site generators.
"""
import sys
from itertools import product
from pathlib import Path

import numpy as np
from scipy.linalg import expm

sys.dont_write_bytecode = True
src = Path(__file__).resolve().parents[3] / "aletheia" / "d92ee5fb-323e-4e01-afa9-c546b27d9322"
sys.path.insert(0, str(src))
import cayley
import pauli_rows as pr

rng = np.random.default_rng(20261220)
n = 256
POP = np.array([i.bit_count() for i in range(1 << 16)], dtype=np.int64)

# --- 1. physical R from scratch: site k -> k+1, then Z on high bit at destination 0
def rot_word(w):
    d = [(w >> (2*k)) & 3 for k in range(4)]
    return d[3] | d[0] << 2 | d[1] << 4 | d[2] << 6
Rphys = np.zeros((n, n))
for w in range(n):
    v = rot_word(w)
    Rphys[v, w] = -1.0 if (v >> 1) & 1 else 1.0
h1 = np.array([[1, 1], [1, -1]]) / np.sqrt(2)
Hsite = np.kron(h1, np.eye(2))  # high bit is the more significant bit of a site
Hd = Hsite
for _ in range(3):
    Hd = np.kron(Hsite, Hd)
Rh = Hd @ Rphys @ Hd
orbs, dest, phase = cayley.frame(4, 2)
Rperm = np.zeros((n, n))
Rperm[np.roll(orbs, -1, axis=1).ravel(), orbs.ravel()] = 1
assert np.allclose(Rh, Rperm), "Hadamard-basis R is not the orbit permutation"
U0 = np.zeros((n, n), complex)
U0[dest, np.arange(n)] = 1j ** phase
assert np.allclose(U0 @ Rperm, 1j * Rperm @ U0)

def random_centralizer(herm):
    M = np.zeros((n, n), complex)
    vals = rng.normal(size=(32, 32, 8)) + 1j * rng.normal(size=(32, 32, 8))
    for a, b, d in product(range(32), range(32), range(8)):
        M[orbs[a, :], orbs[b, (np.arange(8) + d) % 8]] = vals[a, b, d]
    return (M + M.conj().T) / 2 if herm else M

H = random_centralizer(True) * 0.3
assert np.allclose(H @ Rperm, Rperm @ H)
I = np.eye(n)
V = (I + 1j * H) @ np.linalg.inv(I - 1j * H)
Uh = U0 @ V
U = Hd @ Uh @ Hd
assert np.allclose(U.conj().T @ U, I)
assert np.allclose(Rphys @ U @ Rphys.T, -1j * U)
print("1. random slice unitary: unitary and R U R^-1 = -i U in the literal basis")

# --- 2. bilinear Cayley equation in orbit coordinates
v = np.array([[[V[orbs[a, 0], orbs[b, d]] for d in range(8)] for b in range(32)] for a in range(32)])
h = np.array([[[H[orbs[a, 0], orbs[b, d]] for d in range(8)] for b in range(32)] for a in range(32)])
worst = 0.0
for a, b, d in product(range(32), range(32), range(8)):
    lhs = v[a, b, d] - 1j * sum(v[a, c, e] * h[c, b, (d - e) % 8] for c in range(32) for e in range(8))
    rhs = (a == b and d == 0) + 1j * h[a, b, d]
    worst = max(worst, abs(lhs - rhs))
    if a > 3:
        break
assert worst < 1e-9
print("2. coordinate form of V(I-iH)=I+iH: max error %.1e on sampled triples" % worst)

# --- 3 & 4. physical expectations and signed orbits
psi = U.T.reshape(-1) / 16  # word w = a | b << 8 carries U[a, b]
W = np.arange(1 << 16)

def expect(x, z):
    return 1j ** (int(x & z).bit_count() % 4) * np.sum(np.conj(psi[W ^ x]) * (1 - 2 * (POP[W & z] & 1)) * psi)

def qw_hadamard(label):
    x, z = cayley.hadamard_pauli(int(label))
    xa, xb, za, zb = x & 255, x >> 8, z & 255, z >> 8
    a = np.arange(256)
    P = np.zeros((n, n), complex)
    P[a ^ xa, a] = 1j ** (int(xa & za).bit_count() % 4) * (1 - 2 * (POP[a & za] & 1))
    Q = np.zeros((n, n), complex)
    Q[a ^ xb, a] = 1j ** (int(xb & zb).bit_count() % 4) * (1 - 2 * (POP[a & zb] & 1))
    return np.trace(Uh.conj().T @ P @ Uh @ Q.T)

Wset = set(int(t) for test in pr.TESTS for t in pr.cut_rows(pr.to_cut(test))[0])
assert len(Wset) == 299140
G = 0xAAAA
def rotate(x):
    return int(pr.rotate(np.uint32(x)))

bad3 = 0
labels = rng.choice(sorted(Wset), 40, replace=False)
for w in labels:
    x, z = int(w) & 65535, int(w) >> 16
    e = expect(x, z)
    q = qw_hadamard(w)
    bad3 += not (abs(abs(q) - 256 * abs(e)) < 1e-8 and min(abs(q - 256 * e), abs(q + 256 * e)) < 1e-8)
assert bad3 == 0
print("3. q_w(V) = +-256 <w> on 40 random retained labels")

stats = dict(killed=0, kept=0, maxkilled=0.0, maxmod=0.0, kept_in_W=0)
for test in pr.TESTS:
    sites = [pr.LABELS.index(int(c)) for c in test]
    for _ in range(60):
        while True:
            loc = rng.integers(0, 16, size=4)
            x = sum(int(l & 3) << (2 * s) for l, s in zip(loc, sites))
            z = sum(int(l >> 2) << (2 * s) for l, s in zip(loc, sites))
            if ((x | z) & 255) and ((x | z) >> 8):
                break
        e0 = expect(x, z)
        if (x & G).bit_count() & 1:
            stats["maxkilled"] = max(stats["maxkilled"], abs(e0))
            continue
        orbit = []
        a, b = x, z
        for _ in range(4):
            orbit += [(a, b), (a, b ^ G)]
            a, b = rotate(a), rotate(b)
        assert (a, b) == (x, z)
        vals = [expect(*o) for o in orbit]
        stats["maxmod"] = max(stats["maxmod"], max(abs(abs(v_) - abs(e0)) for v_ in vals))
        keys = [(bb << 16) | aa for aa, bb in orbit]
        rows, _ = pr.cut_rows(pr.to_cut(test))
        rep = min(keys)
        if rep in set(map(int, rows)):
            stats["kept"] += 1
            stats["kept_in_W"] += rep in Wset
        else:
            stats["killed"] += 1
            stats["maxkilled"] = max(stats["maxkilled"], abs(e0))
assert stats["maxmod"] < 1e-12 and stats["maxkilled"] < 1e-12 and stats["kept"] == stats["kept_in_W"]
print("4. 720 sampled original tests:", stats)

# --- 5. gauge rows = first variation
orbs2, dest2, phase2, coords, mat, sel = cayley.gauge(4, 2)
Hg = random_centralizer(True) * 0.2
Vg = (I + 1j * Hg) @ np.linalg.inv(I - 1j * Hg)
cvec = np.array([(Hg[orbs[a, 0], orbs[b, d]].imag if im else Hg[orbs[a, 0], orbs[b, d]].real)
                 for a, b, d, im, _ in coords])
gens = [re + 1j * im for re, im in cayley.onsite(4, 2)]
U0d = U0.conj().T
def logdet(M):
    return np.log(abs(np.linalg.det(I + M)))
row = 0
eps = 1e-6
worst = 0.0
for idx, Gm in enumerate(gens):
    assert np.allclose(Gm, Gm.conj().T) and np.allclose(Gm @ Rperm, Rperm @ Gm)
    sides = ["right"] if idx == 0 else ["right", "left"]
    for side in sides:
        def f(t):
            E = expm(1j * t * Gm)
            return logdet(Vg @ E) if side == "right" else logdet(U0d @ E @ U0 @ Vg)
        num = (f(eps) - f(-eps)) / (2 * eps)
        pred = -0.5 * np.trace(Hg @ (Gm if side == "right" else U0d @ Gm @ U0)).real
        fromrow = -4 * mat[row] @ cvec
        worst = max(worst, abs(num - pred), abs(pred - fromrow))
        row += 1
assert row == 15 and worst < 1e-5
print("5. 15 gauge rows equal first variations -tr(HG)/2 (max discrepancy %.1e)" % worst)
print("C1 referee probes: PASS (numerical sanity checks only)")
