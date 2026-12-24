"""L9: apply the L7-review incidence signature (review section 3) to the W8f cell
(EE2t, b_0 = 8, t trivial on Lambda and on B/U, action type (0,0)).

Reuses lean/L7/run_b8.py verbatim for the enumeration, the CD filter, the
GL(Lambda) x GL(B/U) reduction, the marked pairs and the L6 line test; then
applies the intrinsic signature of the L7 review, section 3, to all three lines.
Run from lean/L9:  py leaf_O4_equalEven_w8f.py [eL eB]   (default 0 0)
"""
import os
import sys
import time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "L7"))
sys.path.insert(0, os.path.join(HERE, "..", "L6"))
args = sys.argv[1:]
sys.argv = ["x"]
import run_b8 as R  # noqa: E402

STRONG = False

G, T = R.G, R.T


def signature(L):
    images = [set(T.span(r)) for r in T.rowsum(L)[1:]]
    outputs = set(T.span(sum(L, ()))) - {0}
    return tuple(sorted(sum(y in row for row in images) for y in outputs))


def sig2(L):
    return (signature(L), signature(T.trans(L)),
            tuple(sorted(T.rank(r) for r in T.rowsum(L)[1:])),
            tuple(sorted(T.rank(r) for r in T.rowsum(T.trans(L))[1:])))


def run(eL, eB):
    t0 = time.time()
    GL3, GL2 = R.gl(3), R.gl(2)
    As = set()
    for a in G.enum(eL, eB):
        A = G.matrix(a)
        if not G.cd_ok(A):
            continue
        if (eL, eB) == (0, 0):
            if A[2] != (0, 0, 1):
                continue
            As.add(R.canon00(A, GL3, GL2))
        else:
            As.add(T.normal(A))
    print(f"type ({eL},{eB}): theta classes {len(As)} ({time.time()-t0:.0f}s)", flush=True)
    seen, nline, hist, surv = set(), 0, Counter(), []
    for A in sorted(As):
        for B in T.marked(A):
            for tn in set(T.embeddings(A[:2], B)):
                if (B, tn) in seen:
                    continue
                seen.add((B, tn))
                if not T.regular(B, tn):
                    continue
                nline += 1
                f, g, h = B
                lines = [(tn, (0,) + f, (0,) + v) for v in (g, h, T.plus(g, h))]
                sig = tuple((sig2 if STRONG else signature)(x) for x in lines)
                key = tuple(sorted(sig))
                hist[key] += 1
                if sig[0] == sig[1] == sig[2]:
                    surv.append((A, B, tn, sig[0]))
    print(f"type ({eL},{eB}): marked pairs {len(seen)}, line-test survivors {nline}, "
          f"signature-equal survivors {len(surv)} (strong={STRONG}) ({time.time()-t0:.0f}s)", flush=True)
    print(f"distinct signature triples: {len(hist)}", flush=True)
    for k, v in hist.most_common(8):
        print("  ", v, k, flush=True)
    for s in surv[:10]:
        print("  SURVIVOR", s, flush=True)


if __name__ == "__main__":
    STRONG = len(args) >= 3
    eL, eB = (int(args[0]), int(args[1])) if len(args) >= 2 else (0, 0)
    run(eL, eB)

