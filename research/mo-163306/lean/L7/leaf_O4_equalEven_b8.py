"""L7 EE2 full-pairing certificate WITHOUT the cover hypothesis.

Generalises lean/L6/leaf_O4_equalEven_tensor.py:
  * all four t-action types (eL, eB) on (Lambda, B/U) are enumerated directly
    from equivariance + the norm identity (no 'moves both slots' lemma);
  * the slot-rank-two tests are replaced by the CD-weight conditions that hold
    in EVERY EE2 row with b_0 = 8 (cover or not):
      - Lambda rows (l, m, l+m) have rank >= 2   (strict fixed index on B for M - H),
      - every nonzero column (= beta row, H/X slot) has rank >= 2
                                                 (strict fixed index on C for P - J),
      - no zero row, no zero column, no plane x plane zero block (weight bound).
    s-rows may have rank one (the J-side line member of the non-cover case).
The line test (steps 2-4 of L6 section 3) is reused verbatim.
Run: python leaf_O4_equalEven_b8.py [eL eB]
"""
import sys
from itertools import product

sys.path.insert(0, __file__.rsplit("\\", 2)[0] + "\\L6")
sys.path.insert(0, __file__.rsplit("/", 2)[0] + "/L6")
import leaf_O4_equalEven_tensor as T  # noqa: E402

span, rank, rowsum, trans, normal = T.span, T.rank, T.rowsum, T.trans, T.normal

ROWS = ("l", "m", "s")
COLS = ("y", "x", "v")
ALPHA = 1


def cbit(e):
    return (e >> 1) & 1


def constraints(eL, eB):
    """Equivariance theta(tj,tb) = t theta(j,b) on basis pairs.
    Returned as (xor_terms, cterm): XOR of xor_terms == ALPHA*cbit(cterm)."""
    out = []
    for j, b in product(ROWS, COLS):
        terms = []
        if eL and j == "m":
            terms.append(("l", b))
        if eB and b == "v":
            terms.append((j, "y"))
        if eL and eB and j == "m" and b == "v":
            terms.append(("l", "y"))
        out.append((tuple(terms), (j, b)))
    return out


def fixed_col(b, eB):
    return b != "v" or not eB


def enum(eL, eB):
    cons = constraints(eL, eB)
    zero_c = {c for t, c in cons if not t}  # entries that must be t-fixed
    order = [(j, b) for j in ("m", "l", "s") for b in ("v", "x", "y")]

    def ok_value(key, val):
        if key in zero_c and cbit(val):
            return False
        if key[0] == "s" and fixed_col(key[1], eB) and val not in (0, ALPHA):
            return False
        return True

    def check(a):
        for terms, c in cons:
            if c in a and all(t in a for t in terms):
                acc = 0
                for t in terms:
                    acc ^= a[t]
                if acc != (ALPHA if cbit(a[c]) else 0):
                    return False
        return True

    def forced(a):
        for terms, c in cons:
            if c not in a:
                continue
            miss = [t for t in terms if t not in a]
            if len(miss) == 1:
                acc = ALPHA if cbit(a[c]) else 0
                for t in terms:
                    if t in a:
                        acc ^= a[t]
                return miss[0], acc
        return None

    def rec(a, nb):
        if len(a) == 9:
            yield dict(a)
            return
        fv = forced(a)
        if fv is not None:
            key, val = fv
            if ok_value(key, val):
                a[key] = val
                if check(a):
                    yield from rec(a, max(nb, val.bit_length()))
                del a[key]
            return
        key = next(k for k in order if k not in a)
        n = 1 << nb
        cands = list(range(n)) + [n, n | 2]
        for val in cands:
            if not ok_value(key, val):
                continue
            a[key] = val
            if check(a):
                yield from rec(a, max(nb, val.bit_length()))
            del a[key]

    yield from rec({}, 2)


def matrix(a):
    return tuple(tuple(a[(j, b)] for b in COLS) for j in ROWS)


def cd_ok(A):
    R = rowsum(A)  # index = bitmask over rows (l,m,s)
    # Lambda rows rank >= 2 (masks 1,2,3)
    if any(rank(R[i]) < 2 for i in (1, 2, 3)):
        return False
    if any(rank(r) < 1 for r in R[1:]):
        return False
    C = rowsum(trans(A))
    if any(rank(c) < 2 for c in C[1:]):
        return False
    # no plane x plane zero block: for each row plane, common kernel <= 1 dim
    for p, q in ((1, 2), (1, 4), (2, 4), (1, 6), (2, 5), (4, 3), (3, 5)):
        ker = [k for k in range(1, 8) if span(R[p])[k] == 0 and span(R[q])[k] == 0]
        if len(ker) > 1:
            return False
    return True


def rank_one_rows(A):
    return [i for i, r in enumerate(rowsum(A)) if i and rank(r) == 1]


def main():
    cases = [(int(sys.argv[1]), int(sys.argv[2]))] if len(sys.argv) > 2 else list(
        product(range(2), repeat=2))
    for eL, eB in cases:
        As = set()
        raw = 0
        for a in enum(eL, eB):
            raw += 1
            A = matrix(a)
            if cd_ok(A):
                As.add(normal(A))
        r1 = {}
        for A in As:
            k = len(rank_one_rows(A))
            r1[k] = r1.get(k, 0) + 1
        seen = set()
        survivors = []
        for A in sorted(As):
            for B in T.marked(A):
                for tn in set(T.embeddings(A[:2], B)):
                    if (B, tn) in seen:
                        continue
                    seen.add((B, tn))
                    if T.regular(B, tn):
                        survivors.append((A, B, tn))
        print(f"eL={eL} eB={eB}: raw {raw}, theta {len(As)}, rank-one-row histogram "
              f"{dict(sorted(r1.items()))}, marked pairs {len(seen)}, equal valid "
              f"triples {len(survivors)}", flush=True)
        for s in survivors[:5]:
            print("  survivor", s)


if __name__ == "__main__":
    main()
