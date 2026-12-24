"""Block-structure consistency check for L2 (computer-assisted exact).

Uses the expansion routines of ../check_baseline.py (our own independent replay
of Pandya's Appendix A, not the arXiv supplement) to build, for (n,d)=(8,4), the
linear map  F (57 averaged moments)  ->  entries of every Appendix A matrix.

Checks:
  (B1) ordinary family: 51 nonempty blocks, total dimension 54, and
       sum_blocks dim(dim+1)/2 = 57 = number of averaged moments;
  (B2) the linear map F -> (upper-triangular entries of all ordinary blocks)
       is a bijection Q^57 -> Q^57 (exact rank 57);
  (B3) transposed family: 83 nonempty blocks, total dimension 149, and the
       map F -> (entries of all transposed blocks) has exact rank 57.
(B2)/(B3) are consistent with Proposition D of proof_claudeopus55_r1.md: the
ordinary block data determine Omega in V uniquely.
Run: python -B l2_block_check.py   (from this L2 directory)
"""

import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import check_baseline as cb  # noqa: E402

n, d = 8, 4
orbs = cb.orbits(n)
assert len(orbs) == 57
col = {h: i for i, h in enumerate(orbs)}


def rank(rows):
    rows = [[Fraction(x) for x in r] for r in rows if any(r)]
    rk, ncol = 0, len(orbs)
    for c in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        p = rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i][c] != 0:
                f = rows[i][c] / p[c]
                rows[i] = [x - f * y for x, y in zip(rows[i], p)]
        rk += 1
    return rk


for partial in (False, True):
    expand = cb.expand_degree(n, d, partial)
    blocks, dims, rows = 0, [], []
    for m in range(n + 1):
        for c in range((n - m) // 2 + 1):
            for b in range(n - m - 2 * c + 1):
                a = n - m - 2 * c - b
                sign = (-1) ** (b + c)
                if partial:
                    vs = [{j: 1} for j in range((b + c) % 2, m + 1, 2)]
                else:
                    vs = [{j: 1, m - j: sign} for j in range(m // 2 + 1)
                          if (m - 2 * j) % 3 == 0 and (2 * j < m or sign == 1)]
                if not vs:
                    continue
                blocks += 1
                dims.append(len(vs))
                for i in range(len(vs)):
                    for k in range(i, len(vs)):
                        row = [0] * 57
                        for h, x in expand(cb.raw(a, b, c, m, vs[i], vs[k])).items():
                            row[col[h]] += x
                        rows.append(row)
    rk = rank(rows)
    tri = sum(x * (x + 1) // 2 for x in dims)
    name = "transposed" if partial else "ordinary"
    print(f"{name}: {blocks} blocks, total dim {sum(dims)}, "
          f"sum dim(dim+1)/2 = {tri}, rank of F -> entries = {rk}")
    if partial:
        assert (blocks, sum(dims), rk) == (83, 149, 57)
    else:
        assert (blocks, sum(dims), tri, rk) == (51, 54, 57, 57)
print("ALL BLOCK CHECKS PASSED")
