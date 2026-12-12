"""Audit the exact-box tests in c14 draft 2 without float endpoint comparisons."""

import json
import os
from fractions import Fraction
from pathlib import Path
from runpy import run_path
from time import process_time

for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
             "BLIS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[name] = "1"

from flint import arb, ctx, fmpq
from sympy import Matrix

HERE = Path(__file__).resolve().parent
PREFIX = "aletheia_c14-r5-cubic_"


def q(value):
    x = Fraction(value)
    return arb(fmpq(x.numerator, x.denominator))


def main():
    start = process_time()
    ctx.threads = 1
    original = run_path(str(HERE / (PREFIX + "certify.py")))
    center = original["part1"]()
    original_center = [Fraction(int(x.numerator), int(x.denominator)) for x in center]
    r = Fraction(1, 2**60)
    independent_center = [Fraction(s) for s in ("1.335895e-13", "1.907220e-13", "-1.406921e-13")]
    assert max(abs(c - d) for c, d in zip(original_center, independent_center)) < Fraction("5e-20") < r / 2
    print("Exact centre difference < 5e-20 < half the original radius.")

    ev = original["Ev"]()
    fc, _, jc, _ = ev([q(c) for c in original_center], True)
    _, _, jx, _ = ev([q(c) + arb(0, q(r)) for c in original_center], True)
    inverse = Matrix([[Fraction(float(v.mid())) for v in row] for row in jc]).inv()
    y = [[Fraction(round(Fraction(inverse[i, j]) * 2**40), 2**40)
          for j in range(3)] for i in range(3)]
    assert Matrix(y).det() != 0
    assert all(abs(f) < q("2.8e-35") for f in fc)
    for i in range(3):
        offset = abs(sum(q(y[i][k]) * fc[k] for k in range(3)))
        norm = sum(abs(int(i == j) - sum(q(y[i][k]) * jx[k][j] for k in range(3)))
                   for j in range(3))
        assert norm < q("3e-14")
        assert offset + norm * q(r) < q(r / 2)
    print("On the original exact box: ||F(c)||_inf < 2.8e-35, ||I-YJ(X)||_inf < 3e-14;")
    print("nonsingular dyadic preconditioner maps the original box strictly inside its half-radius box.")

    audit = run_path(str(HERE / (PREFIX + "review1_interval.py")))
    geometry = run_path(str(HERE / "aletheia_c13-stab-moments_review2_interval.py"))["geometry"]
    data = json.loads((HERE / (PREFIX + "certify_data.json")).read_text())
    table = audit["phase_table"]([data["theta0_num_over_2^40"], *data["u_num_over_2^20"]])
    _, _, _, va, tr3, m, *_ = audit["evaluate"](table, geometry(), audit["box"](independent_center, r))
    for label, v, c, radius in (
        ("v_A", va, "1.89708901584672241", "5.52e-18"),
        ("tr(rho^3)", tr3, "0.12598738596029971", "4.28e-18"),
        ("M3", m, "0.1490637877673218276", "5.8e-20"),
    ):
        radius = Fraction(radius)
        c = Fraction(c)
        assert q(c - radius) < v < q(c + radius)
        print(f"Draft decimal centre-radius interval for {label} contains the entire Arb evaluation.")
    print(f"CPU {process_time() - start:.1f} s")


if __name__ == "__main__":
    main()
