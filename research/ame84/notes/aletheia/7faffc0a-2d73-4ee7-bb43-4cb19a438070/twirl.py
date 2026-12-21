"""Full physical, section-exact soft test; LP only mixes exact positive columns."""
from collections import Counter
from functools import lru_cache
from itertools import product
from solve import CASES, FRAMES, HERE, Q, json, lagrangians, np, rational, rows, sys

OUT = HERE / "twirled.json"
F = FRAMES[FRAMES[:, 8] == 8]


@lru_cache(None)
def half(w):
    a = F[:, w]
    h = np.column_stack([np.sum(np.roll(a, r, axis=1)*(16**np.arange(4)), axis=1)
                         for r in range(4)])
    return int(h.min()), len(np.unique(h))


@lru_cache(None)
def orbit(k):
    w = tuple(((k >> (2*i)) & 3) + 4*((k >> (16+2*i)) & 3) for i in range(8))
    x, y = w[:4], w[4:]
    (a,c), (b,d) = half(x), half(y)
    ar, br = half(x[::-1])[0], half(y[::-1])[0]
    pair = {(a,b), (b,a), (ar,br), (br,ar)}
    return min(pair), len(pair)*c*d


def main():
    assert __debug__
    charts, cols, origins, sizes = {}, [], [], {}
    seen = set()
    for tag in (("0123",), ("0124",), ("0135",), ("0147",), ("0134", "0145")):
        nw,c,h,hl,labs,meta = rows(CASES[tag])
        charts[CASES[tag]] = meta
        forbidden = hl + nw[1:4].sum(axis=0)
        for g in lagrangians():
            if forbidden[list(g)].any():
                continue
            assert c[15,list(g)].sum() == 1
            assert not (c[:,list(g)].sum(axis=1)[[i.bit_count() <= 3 for i in range(256)]]-1).any()
            cnt = Counter()
            for j in g:
                for k in labs[j]:
                    rep, size = orbit(k)
                    assert sizes.setdefault(rep, size) == size
                    cnt[rep] += 1
            sig = tuple(sorted(cnt.items()))
            if sig not in seen:
                seen.add(sig)
                cols.append(cnt)
                origins.append((CASES[tag], g))
    names = sorted(sizes)
    counts = np.array([[c[k] for c in cols] for k in names])
    d = [sizes[k] for k in names]
    eq = np.r_[np.ones(len(cols), int), 0].reshape(1,-1)
    B = np.c_[counts, -np.array(d)]
    if "--check" in sys.argv:
        rec = json.loads(OUT.read_text())
    else:
        from scipy.optimize import linprog
        opt = linprog([0]*len(cols) + [1], A_ub=B, b_ub=np.zeros(len(d)), A_eq=eq, b_eq=[1],
                      method="highs-ds")
        assert opt.success
        p = rational(opt.x[:-1])
        rec = {"t": str(Q(opt.fun).limit_denominator(10**8)),
               "atoms": [[origins[i][0], list(origins[i][1]), str(w)] for i,w in enumerate(p) if w],
               "charts": charts, "tilt_rule": "as in solve.verify, before uniform group averaging",
               "dual_eq": str(Q(float(opt.eqlin.marginals[0])).limit_denominator(10**9)),
               "dual_le": {i: str(Q(float(x)).limit_denominator(10**9))
                           for i,x in enumerate(opt.ineqlin.marginals) if abs(x)>1e-14}}
        print("numerical LP", opt.fun, "max primal violation", max(0, -min(opt.ineqlin.residual)))
    assert rec["charts"] == charts
    p = [Q(0)]*len(cols)
    for code,g,w in rec["atoms"]:
        p[origins.index((code, tuple(g)))] = Q(w)
    t = Q(rec["t"])
    load = counts@np.array(p,object)
    assert min(p)>=0 and sum(p)==1 and max(Q(l,n) for l,n in zip(load,d)) == t
    y = Q(rec["dual_eq"])
    z = np.array([Q(rec["dual_le"].get(str(i), rec["dual_le"].get(i,0))) for i in range(len(d))],object)
    assert y==t and max(z)<=0 and min(np.r_[np.zeros(len(p),int),1]-z@B-y*eq[0])>=0
    print("distinct orbit columns/union of low-label orbits", len(cols), len(d))
    print("positive columns / physically occupied four-label orbits / labels", sum(w>0 for w in p),
          sum(l>0 for l in load), sum(n for l,n in zip(load,d) if l))
    print("exact maximum per-physical-label variance", t, "A4", sum(load))
    print("full LP dual only for the chosen positive-column hull; exact factor ensemble gives global upper bound.")
    if "--check" not in sys.argv:
        OUT.write_text(json.dumps(rec,indent=1)+"\n")


if __name__ == "__main__":
    main()
