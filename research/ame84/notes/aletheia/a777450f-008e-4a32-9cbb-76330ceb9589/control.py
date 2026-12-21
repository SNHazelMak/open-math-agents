"""Replay the existing unsectored point; certify its Gamma with integer block polynomials."""
import json
import os
import sys
from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial, lcm, prod
from pathlib import Path

for var in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[var] = "1"
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from analysis.r5s4_sdp import classify, compositions
from analysis.r6s3_sdp3 import exact_rational_hull
from flint import fmpz_mpoly_ctx


def positive_rank(a):
    a = [r[:] for r in a]
    assert all(a[i][j] == a[j][i] for i in range(len(a)) for j in range(len(a)))
    rank = 0
    for i, row in enumerate(a):
        x = row[i]
        assert x >= 0
        if not x:
            assert not any(row[i:])
            continue
        rank += 1
        for j in range(i + 1, len(a)):
            for k in range(i + 1, len(a)):
                a[j][k] -= a[j][i] * row[k] / x
    return rank


def gamma():
    n = 8
    prior = json.loads((ROOT / "certify" / "r6s3_ame84_feasible_cert.json").read_text())
    ts = list(map(Q, prior["ame84_exact_hull"]["rational_interior_t"]))
    h = exact_rational_hull(8, 2)
    v = [Q(0)] * h["P"]["nv"]
    point = [a + sum(t * b[i] for t, b in zip(ts, h["Nu_q"], strict=True))
             for i, a in enumerate(h["u0_q"])]
    assert all(sum(a * x for a, x in zip(row, point)) == rhs for row, rhs in h["rows"])
    for j, x in zip(h["keep_cols"], point, strict=True):
        v[j] = x
    y = dict(zip(h["P"]["ycls"], v[n+1:], strict=True))
    tau = {}
    multis = {}
    rows = [Q(0)] * (n + 1)
    for om in compositions(n, 6):
        tag = classify(om, n, 4)
        val = Q(0) if tag[0] == "zero" else (v[tag[1]] if tag[0] == "z" else y[tag[1]])
        tau[om] = val
        mult = factorial(8) // prod(map(factorial, om))
        mult *= prod(c**k for c, k in zip((1, 15, 15, 15, 90, 120), om))
        rows[n - om[0] - om[1]] += mult * val
        multis[om] = mult
    aw = [comb(n, j) * 15**j * v[j] for j in range(9)]
    assert rows == [65536*x for x in aw]
    assert aw == [1, 0, 0, 0, 0, 840, 4620, 21000, 39075]
    assert sum(multis.values()) == 16**16
    def product_coeff(i, k, lo, hi):
        return sum(comb(i,j)*lo**j*comb(8-i,k-j)*hi**(k-j)
                   for j in range(max(0,k+i-8),min(k,i)+1))
    for i in range(9):
        assert sum(v[k]*product_coeff(i,k,-1,15) for k in range(9)) == 65536*v[i]
    shadows = [sum(v[k]*product_coeff(i,k,-5,3) for k in range(9))/65536 for i in range(9)]
    assert all(x >= 0 and not (i%2 and x) for i,x in enumerate(shadows))
    print("individual ordinary MacWilliams and ququart bilinear shadow: PASS")
    denom = lcm(*(x.denominator for x in tau.values()))
    coeff = {k: int(x*denom) for k, x in tau.items()}
    comp_coeff = {k: int(v[n-k[0]-k[3]]*denom)-z for k,z in coeff.items()}
    ctx = fmpz_mpoly_ctx.get(("a", "b", "c", "d", "e", "f"))
    a, b, c, d, e, f = ctx.gens()
    B = (a, 15*b, c, d+6*e+8*f)
    det = B[0]*B[3] - B[1]*B[2]
    ranks = [Counter(),Counter()]
    for s, m, l in compositions(n, 3):
        for j in range(s//2 + 1):
            k = s-2*j
            pre = det**j * (d+e-2*f)**m * (d-3*e+2*f)**l
            mats = [[],[]]
            for i in range(k + 1):
                rs = [[],[]]
                for t in range(k + 1):
                    poly = sum(comb(k-t, q)*comb(t, i-q) * B[0]**(k-t-q) * B[2]**q
                               * B[1]**(t-i+q) * B[3]**(i-q)
                               for q in range(max(0, i-t), min(i, k-t)+1))
                    z = [0,0]
                    for om,vv in (pre*poly).terms():
                        z[0] += coeff[om]*int(vv)
                        z[1] += comp_coeff[om]*int(vv)
                    for rr, val in zip(rs,z):
                        rr.append(Q(val*15**i, comb(k, i)))
                for mat, rr in zip(mats,rs):
                    mat.append(rr)
            for count,mat in zip(ranks,mats):
                count[k+1, positive_rank(mat)] += 1
    for name,count in zip(("Gamma","difference companion"),ranks):
        print(name, "orbit histograms", len(tau), "PSDs", sum(count.values()),
              "order/rank/multiplicity", sorted((m,r,c) for (m,r),c in count.items()))
    print("exact point coordinates", list(map(str, ts)), "weight enumerator", list(map(int, aw)))
    print("all full row sums, exact affine chart and rational PSD: PASS")


def negative():
    h = exact_rational_hull(7, 1)
    assert h["inconsistent"]
    print("7-qubit stronger C3 affine control: inconsistent;", h["n_rows"], "equations")
    val = sum((-1)**j * comb(8, j)*Q(1, 3**min(j, 8-j)) for j in range(9))
    assert val < 0
    print("8-qutrit all-antisymmetric shadow (unnormalized):", val)


def numerical():
    from analysis.r5s4_sdp import solve
    for n,m in [(7,1),(8,2)]:
        fit = solve(n,m,use_W=False,use_C3=False,solver="CLARABEL")
        print("numerical Gamma-only", n,2**m,fit["status"],fit["lam"])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    gamma()
    negative()
    if "--numerical" in sys.argv:
        numerical()
