"""Convention and gradient checks for the C3 screening code (claudeopus55, round 1).

Exact parts: the twist identities are checked on Gaussian-integer witnesses
(integer arithmetic in float64, far below 2^53). The rest is numerical.
"""
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ALE = HERE.parents[2] / "aletheia" / "36426e0b-0034-4477-afa5-8711502fdc9b"
sys.path.insert(0, str(ALE))
from model import coeffs  # noqa: E402

from c3_common_claudeopus55_r1 import (CUTS35, I0, CayleyProblem, QS, R, T_physical, U_from_blocks,
                                        U_from_psi, blocks_from_U, cut_errors_sq, haar, psi_from_U)

rng = np.random.default_rng(7)

# 1. T = R (x) R in the A|B flattening, on an arbitrary vector.
x = rng.normal(size=65536) + 1j * rng.normal(size=65536)
Ux = U_from_psi(x)
assert np.allclose(U_from_psi(T_physical(x)), R @ Ux @ R.T)
print("check: T psi corresponds to R U R^T in the A|B flattening (random vector)")

# 2. Random block point lies in the flat slice of V_{-i}.
W = [haar(32, rng) for _ in range(8)]
U = U_from_blocks(W)
assert np.allclose(U.conj().T @ U, np.eye(256))
psi = psi_from_U(U).ravel()
assert np.allclose(T_physical(psi), -1j * psi)
print("check: random blocks give unitary U and T psi = -i psi")

# 3. Exact chart witnesses W1, W2 of L3/chart_witnesses_claudeopus55_r1.out.
def chart(y):
    a, b, c, d = y
    return np.array([a, b, 1j * a, c, -c, d, -b, 1j * d])


for y, bad in (((1, 1, 1, -1j), {"0123", "0124", "0145", "0236", "0367"}),
               ((1, 1, 1j, 1), {"0126", "0134", "0135", "0136", "0147"})):
    t = coeffs(chart(y))
    assert np.array_equal(T_physical(t), -1j * t)
    Ut = U_from_psi(t)
    nrm = np.vdot(t, t).real
    Ut = Ut * 16 / np.sqrt(nrm)
    assert np.allclose(Ut.conj().T @ Ut, np.eye(256))
    Wt = blocks_from_U(Ut)
    assert np.allclose(U_from_blocks(Wt), Ut)
    for w in Wt:
        assert np.allclose(w.conj().T @ w, np.eye(32))
    e = cut_errors_sq(t, ["0246"] + list(I0) + ["0134", "0136", "0145"])
    from c3_common_claudeopus55_r1 import TESTS
    e12 = dict(zip(TESTS, cut_errors_sq(t, TESTS)))
    got = {c for c, v in e12.items() if v > 1e-12}
    assert got == bad, (got, bad)
    print(f"check: chart witness y={y}: literal -i eigenvector, flat on 0246, blocks unitary; "
          f"nonflat reps {sorted(got)}; squared errors there {[round(e12[c], 6) for c in sorted(got)]}")

# 4. Gradient by finite differences.
prob = CayleyProblem(I0, W)
x0 = 0.05 * rng.normal(size=16384)
f0, g0 = prob.fg(x0)
d = rng.normal(size=16384)
for h in (1e-4, 1e-5, 1e-6):
    fp, _ = prob.fg(x0 + h * d)
    fm, _ = prob.fg(x0 - h * d)
    print(f"fd check h={h:g}: directional {(fp - fm) / (2 * h):.10f} vs analytic {g0 @ d:.10f}")
# Objective equals direct cut evaluation on the tensor.
Ws, _ = prob.blocks(x0)
U = U_from_blocks(Ws)
assert abs(f0 - cut_errors_sq(psi_from_U(U).ravel(), I0).sum()) < 1e-9
print("check: objective equals direct cut-error evaluation")
print("random Haar point: sum over I0 of e_C^2 =", round(f0, 4), "; all 35 cuts:",
      round(cut_errors_sq(psi_from_U(U).ravel(), CUTS35).sum(), 4))
