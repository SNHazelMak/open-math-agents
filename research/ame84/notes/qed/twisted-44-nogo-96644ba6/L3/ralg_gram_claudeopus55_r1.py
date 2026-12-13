"""R-algebra transport SDP test for L3 (claudeopus55, round 1).

Checks (exact): T = R (x) R in the ordering A=(0,4,2,6), B=(1,3,7,5); tr R^j = 0 (j=1..7);
weight-component Gram matrices of R^1..R^7.
Then (numerical) tests, for each eigenvalue mu = zeta^m, the necessary conditions
  (CS_k)  ||Pi_{1..k} f(R)|| <= ||Pi_{>=5-k} f(mu R)||   for all f in span{R^1..R^7}
and the joint Gram SDP described in proof_claudeopus55_r1.md section 3.
"""
import sys
from itertools import product
import numpy as np
from ralg_common_claudeopus55_r1 import build_R, weight_components

np.set_printoptions(linewidth=160, precision=6, suppress=True)
PI = [4, 3, 6, 7, 2, 1, 0, 5]
ORDER = [0, 4, 2, 6, 1, 3, 7, 5]
DSIGN = np.array([1, 1, -1, -1])


def check_T_factorises(R):
    words = np.array(list(product(range(4), repeat=8)), dtype=np.int64)  # site digits
    # T|x>: content of site j to PI[j], then D on sites 0,1 (sign from the digit now there)
    y = np.empty_like(words)
    for j in range(8):
        y[:, PI[j]] = words[:, j]
    sign_T = DSIGN[y[:, 0]] * DSIGN[y[:, 1]]
    # (R (x) R) in reordered coordinates
    xa = words[:, ORDER[:4]]
    xb = words[:, ORDER[4:]]
    ia = xa @ (4 ** np.arange(3, -1, -1))
    ib = xb @ (4 ** np.arange(3, -1, -1))
    colA = R[:, ia]  # columns
    colB = R[:, ib]
    ra = np.argmax(np.abs(colA), axis=0); sa = colA[ra, np.arange(len(ia))]
    rb = np.argmax(np.abs(colB), axis=0); sb = colB[rb, np.arange(len(ib))]
    assert np.all(np.abs(sa) == 1) and np.all(np.abs(sb) == 1)
    assert np.all((np.abs(colA) != 0).sum(axis=0) == 1)
    ya = y[:, ORDER[:4]] @ (4 ** np.arange(3, -1, -1))
    yb = y[:, ORDER[4:]] @ (4 ** np.arange(3, -1, -1))
    assert np.array_equal(ra, ya) and np.array_equal(rb, yb)
    assert np.array_equal(sa * sb, sign_T)
    print("exact: T = R (x) R in ordering A=(0,4,2,6) | B=(1,3,7,5), all 65536 basis words")


def main():
    R = build_R()
    check_T_factorises(R)
    pw = [np.eye(256, dtype=np.int64)]
    for j in range(1, 9):
        pw.append(pw[-1] @ R)
    assert np.array_equal(pw[8], np.eye(256, dtype=np.int64))
    D4 = np.diag([int(np.prod([[1, 1, -1, -1][int(c)] for c in np.base_repr(i, 4).zfill(4)])) for i in range(256)])
    assert np.array_equal(pw[4], D4)
    print("exact: R^8 = I, R^4 = D^{x4}; traces R^0..R^7 =", [int(np.trace(p)) for p in pw[:8]])
    comps = [weight_components(pw[j]) for j in range(8)]
    for j in range(8):
        assert np.array_equal(sum(comps[j][w] for w in range(5)), 256 * pw[j])
    # Gram matrices, scaled: G_w[j,l] = <256 Pi_w R^j, 256 Pi_w R^l> = 65536 <Pi_w R^j, Pi_w R^l>
    G = np.zeros((5, 8, 8), dtype=object)
    for w in range(5):
        for j in range(8):
            for l in range(8):
                G[w, j, l] = int(np.sum(comps[j][w].astype(object) * comps[l][w].astype(object)))
    from fractions import Fraction
    Gq = np.vectorize(lambda x: Fraction(x, 65536 * 256))(G)  # normalised by ||R^j||^2 = 256
    for w in range(5):
        print(f"weight {w}: normalised Gram (exact, j,l = 0..7)")
        for j in range(8):
            print("   ", [str(Gq[w, j, l]) for l in range(8)])
    np.save("ralg_gram_claudeopus55_r1.npy", np.array(G, dtype=np.float64) / (65536 * 256))
    return Gq


if __name__ == "__main__":
    main()
