"""COMPUTER-ASSISTED EXACT: cut-function classes of the 13 orbit reps on the 4-dim encoded T=-i chart.

Replicates the symbolic expansion of notes/aletheia/36426e0b-.../subsector.py (reviewed) but records
which class (A = f_0123, B = f_0126, C = f_0127) each L2 representative, in particular 0246, belongs to.
Then on the flat locus f_0246 = 0 the identity A+B = 2eo + squares gives max(f) >= 1/4.
"""
import sys
from pathlib import Path
import numpy as np
import sympy as sp

HERE = Path(__file__).resolve().parent
ALE = HERE.parents[2] / "aletheia" / "36426e0b-0034-4477-afa5-8711502fdc9b"
sys.path.insert(0, str(ALE))
from barrier import chart  # noqa: E402
from model import coeffs, normalizer, logical  # noqa: E402
from frame import sym  # noqa: E402

REPS = ['0246', '0123', '0124', '0126', '0127', '0134', '0135', '0136', '0145', '0147', '0235', '0236', '0367']


def main():
    Q = np.array([chart(y) for y in np.eye(4)]).T
    assert np.array_equal(Q.conj().T @ Q, 2 * np.eye(4))
    for y in np.eye(4):
        t = coeffs(chart(y))
        assert np.array_equal(sym(t), -1j * t)
    t = sp.symbols('r:4') + sp.symbols('s:4')
    r = sp.Matrix(t)

    def expectation(m):
        real = np.block([[m.real, -m.imag], [m.imag, m.real]])
        assert np.array_equal(2 * real, np.rint(2 * real))
        M = sp.Matrix(np.rint(2 * real).astype(int)) / 2
        return (r.T * M * r)[0].expand()

    en = {}
    for rep in REPS:
        c = tuple(map(int, rep))
        en[rep] = sp.expand(sum(expectation(Q.conj().T @ logical(a, b) @ Q / 2) ** 2
                                for a, b in normalizer(c) if a or b))
    A, B, C = en['0123'], en['0126'], en['0127']
    cls = {rep: next(k for k, v in (('A', A), ('B', B), ('C', C)) if sp.expand(en[rep] - v) == 0) for rep in REPS}
    print("class of each rep (A=f_0123, B=f_0126, C=f_0127):", cls)
    p = [t[j] ** 2 + t[j + 4] ** 2 for j in range(4)]
    e = p[0] + p[3]; o = p[1] + p[2]
    assert sp.expand(C - (e - o) ** 2 - 2 * (p[0] - p[3]) ** 2 - 2 * (p[1] - p[2]) ** 2) == 0
    X = 2 * (t[0] * t[3] + t[4] * t[7]); Y = 2 * (t[1] * t[2] + t[5] * t[6])
    rest = sp.expand(A + B - 2 * e * o - (X - Y) ** 2 - (p[0] - p[3]) ** 2 - (p[1] - p[2]) ** 2)
    # rest must be (S^2+L^2)/2 >= 0; check it is a sum of squares by the subsector identity
    I2 = np.eye(2); px = np.array([[0, 1], [1, 0]]); py = np.array([[0, -1j], [1j, 0]]); pz = np.diag([1, -1])
    S = expectation(np.kron(I2, px) - np.kron(py, pz)); L = expectation(np.kron(px, I2) - np.kron(pz, py))
    assert sp.expand(rest - (S ** 2 + L ** 2) / 2) == 0
    print("exact identities (unit-norm chart, numerators over ||y||^4 = 1):")
    print("  C = (e-o)^2 + 2(|a|^2-|d|^2)^2 + 2(|b|^2-|c'|^2)^2,  A+B = 2eo + (X-Y)^2 + ... + (S^2+L^2)/2")
    assert cls['0246'] == 'C'
    print("0246 is of class C, so f_0246 = 0 on the unit chart forces e = o = 1/2, hence A + B >= 1/2:")
    print("  on (flat slice) meet (encoded chart), max(f_0123, f_0126) >= 1/4, i.e. max cut error >= 1/2.")


if __name__ == "__main__":
    main()
