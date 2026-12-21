"""Score the interrupted cycle's saved iterates; no optimization, no writes."""
import os
import pickle
import sys

import numpy as np

from cert_verify import OLD

os.chdir(OLD)  # Its read-only helpers resolve inputs relative to the cwd.
sys.path.insert(0, str(OLD))
import bm_mix as bm
import bm_diag as bd
import readout as ro


def residuals(L, M, target):
    a = bm.spread(L)
    b = bm.spread(M, ro.U_PHASE)
    result = []
    for k, A in (("aL", a), ("aG", ro.THETA[:, None]*a),
                 ("bL", ro.THETA[:, None]*b), ("bG", b)):
        e = (abs(bm.wb(A))**2).sum(axis=1) - target[k]
        result.append(float(e @ e))
    return result


def coupling(L, M):
    negative, outside = 0., 0.
    diag = (L*L).sum(axis=1) - (abs(M)**2).sum(axis=1)
    for i in range(0, len(L), 128):
        V = L[i:i+128] @ L.T
        U = M[i:i+128] @ M.conj().T
        neg = np.minimum(V, 0)
        err = np.maximum(abs(U)-V, 0)
        np.fill_diagonal(err[:, i:i+len(err)], 0)
        negative += (neg*neg).sum()
        outside += (err*err).sum()
    sums = np.bincount(bd.KO, weights=diag)
    return (negative, outside, diag @ diag), sums @ sums


def main():
    with np.load("witness_class0_float.npz") as f:
        target = {k: f[k] for k in f}
    for r in (2, 16):
        a, b = np.load(f"bm_mix_r{r}_all.npy").reshape(2, ro.NK, r)
        z = a + 1j*b
        es = residuals(abs(z)**2, z*z, target)
        print("genuine factors", r, "readout SSE", sum(es), "per aL,aG,bL,bG:", es)
    for model in ("diag", "relax"):
        x = np.load(f"bm_{model}_16_16.npy").reshape(3, ro.NK, 16)
        L, M = x[0], x[1] + 1j*x[2]
        es = residuals(L, M, target)
        errs, grouped = coupling(L, M)
        print(model, "readout SSE", sum(es), "grouped diagonal SSE", grouped)
        print("DNN, off-diagonal coupling, individual diagonal SSE:", *errs, "sum:", sum(errs))

    def cached(name):
        with open(name, "rb") as f:
            return pickle.load(f)

    B = cached("blocks.pkl")
    RC = cached("readout_coeffs.pkl")
    reps = cached("char_classes.pkl")["classes"]
    structure = cached("gamma_structure.pkl")
    rep_counts = np.bincount(structure["rep_of"])
    sizes = []
    for r in structure["reps"]:
        root, _, _, types = structure["data"][r]
        counts = np.bincount(root)
        sizes.extend(rep_counts[r] * counts[j] for j in sorted(types))
    assert sum(sizes) == ro.NK**2
    with np.load("ap_V.npz") as f:
        P, Q = f["P"], f["Q"]
    print("AP endpoint: weighted gap, min Q:",
          np.sqrt(np.dot(sizes, (P-Q)**2)), Q.min())
    with np.load("sdp_Vonly_primal.npz") as f:
        v, t = f["v"], float(f["t"])
    with np.load("label_classes.npz") as f:
        for kind in ("L", "G"):
            ids, coeff = RC[kind]
            rhs = np.array([target["a"+kind][f[kind] == c].sum() for c in ids])
            print("AP Q", kind, "max absolute class residual",
                  abs(coeff @ Q / ro.NK**2 - rhs).max())
            print("SDP V-only", kind, "max absolute class residual",
                  abs(coeff @ v / ro.NK**2 - rhs).max())
    small = []
    for j in sorted(reps):
        m = len(B["blocksV"][j])
        if m:
            sl = slice(B["offV"][j], B["offV"][j]+m*m)
            E = (B["BV"][sl] @ v).reshape(m, m)
            small.append(np.linalg.eigvalsh((E + E.T)/2)[0])
    print("SDP V-only: stored t, min v, min raw block eig, min shifted eig:",
          t, v.min(), min(small), min(small)+t)


if __name__ == "__main__":
    main()
