"""EXPLORATION (numerical): the extra first-order directions of I0 minus {c} at the c-singleton witness."""
import sys, numpy as np
from scipy.linalg import expm
import rigidity_exact_claudeopus55_r2 as R

I0 = R.I0; I1 = R.I1
def cut_err2(psi, label):
    # e^2 = ||256 rho_S - I||_F^2 / 256 with psi normalised; S = qubit mask of label
    m = R.cut_mask(label)
    S = [i for i in range(16) if m >> i & 1]; Sc = [i for i in range(16) if not m >> i & 1]
    t = psi.reshape((2,)*16)  # axis 0 = bit 15 ... axis 15 = bit 0
    ax = lambda bits: [15 - i for i in bits]
    M = np.transpose(t, ax(S) + ax(Sc)).reshape(256, 256)
    G = 256 * (M @ M.conj().T) / np.vdot(psi, psi).real
    return np.linalg.norm(G - np.eye(256)) ** 2 / 256

def pauli_mat_A(a, b):
    # 256x256 matrix of X^a Z^b on bits 0..7, acting on index y (bit i of y = qubit i)
    y = np.arange(256)
    M = np.zeros((256, 256), complex)
    s = 1 - 2 * np.array([bin(v).count("1") & 1 for v in ((y ^ a) & b)])
    M[y, y ^ a] = s  # (X^a Z^b f)(y) = s(y) f(y^a)  -> row y, column y^a
    return M

wit = sys.argv[1]; sysname = sys.argv[2]
bits = (R.tv.SINGLES | {"+".join(k): v for k, v in R.tv.PAIRS.items()})[wit]
rows, q, v, gam, phi = R.setup(bits)
a, b, k = R.find_twists(phi)[0]
classes, _ = R.commutant_basis(a & 0xFF, b & 0xFF)
Isys = I0 if sysname == "I0" else I1
bad = wit.split("+")
sat = [t for t in R.TESTS if t not in bad and t in Isys]
masks = [R.cut_mask(t) for t in sat]
J = R.build_J(classes, gam, q, v, masks)
hit = set()
for rowsd in J:
    for d in rowsd.values():
        hit |= {c for c, val in d.items() if val}
acols = set(R.a_gauge_coords(classes, a & 0xFF, b & 0xFF))
bv = R.b_gauge_coords(classes, gam, q, v, a & 0xFF00, b & 0xFF00)
gsup = acols | {c for kv in bv for c in kv}
extra = sorted(set(range(8192)) - hit - gsup)
print("system", sysname, "minus", bad, "satisfied part", sat, "extra classes", extra)
Hs = []
for c in extra:
    print("class", c, [(f"{x:08b}", f"{z:08b}", ck) for (x, z, ck) in classes[c]])
    H = sum((1j ** ck) * pauli_mat_A(x, z) for (x, z, ck) in classes[c])
    assert np.allclose(H, H.conj().T)
    Hs.append(H)
for i in range(len(Hs)):
    for j in range(len(Hs)):
        print("commute", i, j, np.allclose(Hs[i] @ Hs[j], Hs[j] @ Hs[i]), end="; ")
print()
# psi in 16-qubit index x (bit i = qubit i); A operator acts on low byte
Phi = phi.astype(complex).reshape(256, 256)  # row = high byte (B), col = low byte (A)
rng = np.random.default_rng(0)
for ci in range(len(Hs)):
    for tt in (0.2, 0.5, np.pi / 4):
        Uop = expm(1j * tt * Hs[ci]); psi = (Phi @ Uop.T).reshape(-1)
        print('single class', extra[ci], 't', round(tt, 3), {t: round(cut_err2(psi, t), 6) for t in R.TESTS})
for trial in range(3):
    tvec = rng.uniform(-np.pi, np.pi, len(Hs)) if trial else np.zeros(len(Hs))
    Uop = expm(1j * sum(t * H for t, H in zip(tvec, Hs)))
    psi = (Phi @ Uop.T).reshape(-1)
    errs = {t: round(cut_err2(psi, t), 6) for t in R.TESTS}
    print("t =", np.round(tvec, 3), errs)

