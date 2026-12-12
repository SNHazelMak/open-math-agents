"""Check whether a rational-coefficient moment vector is possible even at degree four."""
from analysis.team_sdp_r6_c4 import E, PTS, keys, np
from analysis.team_sdp_r6_exact import exact_rows
from sympy import QQ
from sympy.polys.matrices import DomainMatrix


def run():
    reps0, key0 = keys(PTS[0])
    reps1, key1 = keys(E)
    labels, ids = np.unique(np.stack((key0, key1)), return_inverse=True)
    i0, i1 = ids.reshape(2, *key0.shape)
    m = len(labels)
    eq = exact_rows(reps0, reps1, i0, i1, m, flat=True)
    a, b, rhs = eq[:, :m], eq[:, m:2*m], eq[:, 2*m:]
    rows = np.unique(np.vstack((np.hstack((a, rhs)), np.hstack((b, 0*rhs)))), axis=0)
    matrix = DomainMatrix.from_list(rows.tolist(), QQ)
    rr, piv = matrix.rref()
    assert m in piv
    print(f"rational-only affine system: {rows.shape[0]} rows, {m} variables")
    print(f"coefficient rank={len(piv)-1}; augmented rank={len(piv)}")
    print(f"exact contradictory RREF row: {rr.to_Matrix()[len(piv)-1, :]}")
    print("Consequently any degree-six witness needs nonrational moments.")


if __name__ == "__main__":
    run()
