"""Independent numerical low spectrum of J^T J without assembling the dense Gram."""

import sys

import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh
from threadpoolctl import threadpool_limits

import c3_common_claudeopus55_r1 as c3
from rigidity_claudeopus55_r2 import load, skew_basis


def main(name):
    weights = load(name)
    U = c3.U_from_blocks(weights)
    physical = c3.psi_from_U(U)
    errors = c3.cut_errors_sq(physical, c3.TESTS)
    cuts = [c for c, e in zip(c3.TESTS, errors) if e < 1e-12]
    assert len(cuts) in (10, 11), (cuts, errors)
    M = []
    for cut in cuts:
        order = c3.cut_perm(cut)
        f = physical.transpose(order).reshape(256, 256)
        M.append((order, np.argsort(order), np.ascontiguousarray(f),
                  np.ascontiguousarray(f.conj().T)))
    blocks = np.stack(weights)
    basis = skew_basis().reshape(1024, 1024)
    dual = basis.conj()
    Ainv = np.argsort(c3.PERM_A)

    def tangent(v):
        xi = (v.reshape(8, 1024) @ basis).reshape(8, 32, 32)
        return c3.psi_from_U(c3.U_from_blocks(blocks @ xi))

    def adjoint(p):
        dp = c3.U_from_psi(p)
        Z = np.stack(c3.blocks_from_U(dp))
        xp = blocks.conj().transpose(0, 2, 1) @ Z
        return (xp.reshape(8, 1024) @ dual.T).real.ravel()

    def gram(v):
        dp = tangent(v)
        adj = np.zeros(c3.SHAPE, complex)
        for order, reverse, f, fh in M:
            df = dp.transpose(order).reshape(256, 256)
            k = df @ fh
            adj += (2 * (k + k.conj().T) @ f).reshape(c3.SHAPE).transpose(reverse)
        return adjoint(adj)

    rng = np.random.default_rng(124)
    v = rng.normal(size=8192)
    dv = tangent(v)
    manual = 0
    for order, _, f, fh in M:
        df = dv.transpose(order).reshape(256, 256)
        l = df @ fh + f @ df.conj().T
        manual += np.vdot(l, l).real
    via_gram = v @ gram(v)
    print(name, "cuts", cuts, "maximum retained residual", max(e for e in errors if e < 1e-12))
    print("Rayleigh cross-check:", via_gram, manual, flush=True)
    assert np.isclose(via_gram, manual, rtol=1e-12)
    G = LinearOperator((8192, 8192), matvec=gram, dtype=np.float64)
    vals, vecs = eigsh(G, k=20, which="SA", ncv=84, v0=v, tol=1e-11)
    eig_res = max(np.linalg.norm(gram(w) - a * w) for a, w in zip(vals, vecs.T))
    print("lowest eigenvalue estimates:", vals.tolist())
    print("number with abs < 1e-8:", int(sum(abs(vals) < 1e-8)), "max Ritz residual:", eig_res)


if __name__ == "__main__":
    with threadpool_limits(limits=4, user_api="blas"):
        main(sys.argv[1])
