"""Run the b_0=8 certificate per action type; (0,0) reduced by GL(Lambda) x GL(B/U)."""
import sys, time
from itertools import product
sys.argv_saved = list(sys.argv); sys.argv = ['x']
import leaf_O4_equalEven_b8 as G
T = G.T


def gl(n):
    out = []
    for cols in product(range(1, 1 << n), repeat=n):
        if T.rank(list(cols)) == n:
            out.append(cols)
    return out


def apply_cols(A, g):
    # new column k = combination g[k] of old columns
    return tuple(tuple(T.span(row)[g[k]] for k in range(3)) for row in A)


def apply_rows(A, h):
    R = T.rowsum(A)
    return (R[h[0]], R[h[1]], A[2])


def canon00(A, GL3, GL2):
    best = None
    for g in GL3:
        Ag = apply_cols(A, g)
        if Ag[2] != (0, 0, 1):
            continue
        for h in GL2:
            c = T.normal(apply_rows(Ag, h))
            if best is None or c < best:
                best = c
    return best


def run(eL, eB):
    t0 = time.time()
    As = set()
    GL3, GL2 = gl(3), gl(2)
    for a in G.enum(eL, eB):
        A = G.matrix(a)
        if not G.cd_ok(A):
            continue
        if (eL, eB) == (0, 0):
            if A[2] != (0, 0, 1):
                continue
            As.add(canon00(A, GL3, GL2))
        else:
            As.add(T.normal(A))
    print(f"eL={eL} eB={eB}: theta classes {len(As)} ({time.time()-t0:.0f}s)", flush=True)
    seen = set(); surv = []
    for A in sorted(As):
        for B in T.marked(A):
            for tn in set(T.embeddings(A[:2], B)):
                if (B, tn) in seen:
                    continue
                seen.add((B, tn))
                if T.regular(B, tn):
                    surv.append((A, B, tn))
    print(f"eL={eL} eB={eB}: marked pairs {len(seen)}, equal valid triples {len(surv)} ({time.time()-t0:.0f}s)", flush=True)
    for s in surv[:10]:
        print('  survivor', s, flush=True)


if __name__ == '__main__':
    
    eL, eB = int(sys.argv_saved[1]), int(sys.argv_saved[2])
    run(eL, eB)
