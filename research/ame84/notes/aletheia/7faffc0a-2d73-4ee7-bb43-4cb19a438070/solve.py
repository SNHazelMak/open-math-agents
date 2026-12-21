"""Primal/dual sandwich for free-moment SDP feasibility on full-label subproblems.

The code chart is for primal discovery only. Lower bounds from its LP apply
only in that chart. --check replays the saved data without invoking a solver.
"""
import contextlib
from fractions import Fraction as Q
import io
import json
from itertools import product
from logical import *

TAG = ("0124",)
CODE = CASES[TAG]
OUT = HERE / "primal.json"
MODES = ("hard18", "hard24-H", "balanced48-H", "uniform-H")


def rows(code=CODE):
    nw, cuts, (bs, span, logz, ax, twist) = chart(code)
    ga, gb, ha, hb, v, adj = twist
    dirs = (ga + 4*ha, gb + 4*hb)
    # Each frame is graph -> physical. The four Pauli generator signs of its
    # lift are initially positive, then conjugate by X_high when needed.
    frames, etas = [], []
    for d, wanted in zip(dirs, ((-1)**(adj//2), 1)):
        f = next(f.tolist() for f in FRAMES if f[d] == 8)
        p = []
        yy = lambda i: ((i & 3) & (i >> 2)).bit_count()
        for i in range(16):
            phase, src = yy(i), 0
            for bit in (1, 2, 4, 8):
                if bit & i:
                    u = f[bit]
                    phase += yy(src)+yy(u)-yy(src ^ u)+2*((src >> 2) & u & 3).bit_count()
                    src ^= u
            assert phase % 2 == 0
            p.append((-1)**((phase % 4)//2))
        if p[d] != wanted:
            p = [s*(-1)**sp(2, f[i]) for i, s in enumerate(p)]
        assert p[d] == wanted
        frames.append(f)
        etas.append(p)
    # Each physical normalizer label has one logical image; all omitted
    # syndrome cosets have identically zero expectations on this chart.
    Hcount = np.zeros((2, 64), int)
    Hlow = np.zeros(64, int)
    labels = [[] for _ in range(64)]
    for i, b in enumerate(span):
        z = ax ^ b
        w = WT[I | z]
        phys = [np.array(frames[j//4])[((I >> (2*j)) & 3) | (((z >> (2*j)) & 3) << 2)]
                for j in range(8)]
        dd = np.stack([phys[j] ^ phys[j+2] for j in (0, 1, 4, 5)])
        for h in (0, 1):
            sel = (dd == 8*h).all(axis=0)
            Hcount[h, i::8] = np.bincount(logz[sel], minlength=8)
            Hlow[i::8] += np.bincount(logz[sel & (w > 0) & (w <= 4)], minlength=8)
        sel = np.flatnonzero(w == 4)
        for k in sel:
            a = sum((int(t[k]) & 3) << (2*j) for j, t in enumerate(phys))
            c = sum((int(t[k]) >> 2) << (2*j) for j, t in enumerate(phys))
            labels[i + 8*int(logz[k])].append(a | (c << 16))
    assert [len(v) for v in labels] == nw[4].tolist()
    return nw, cuts, Hcount, Hlow, labels, {
        "graph_code": code, "twist": list(twist), "shift_basis": bs,
        "graph_to_physical_frames": frames, "generator_lift_sign_tables": etas}


def setup(mode, nw, cuts, Hlow):
    family = lagrangians()
    h = nw[1:4].sum(axis=0) > 0
    if mode != "hard18":
        h |= Hlow > 0
    gs = [g for g in family if not h[list(g)].any()]
    if mode.startswith("hard"):
        g = min(gs, key=lambda a: (int(nw[4,list(a)].sum()), a))
        exc = set(g)
    elif mode == "balanced48-H":
        pairs = [(g, k) for g in gs for k in gs if g < k and not nw[4,list(set(g)&set(k))].any()]
        g, k = min(pairs, key=lambda p: (int(nw[4,list(set(p[0])|set(p[1]))].sum()), p))
        exc = set(g)|set(k)
    else:
        exc = set(range(64))
    keep = np.flatnonzero(~(h | ((nw[4] > 0) & ~np.isin(np.arange(64), list(exc)))))
    low = np.array([i for i in keep if nw[4, i]], int)
    gs = [g for g in gs if set(g) <= set(keep)]
    # Physical zero-output projector equations. Nonzero outputs, with the
    # same full M, are verified independently after recovering the primal.
    big = [i for i in range(256) if 5 <= i.bit_count() <= 7]
    eq = np.vstack((W - 8*np.eye(64, dtype=int), np.eye(1, 64, dtype=int), cuts[big]))[:, keep]
    val = [0]*64 + [1] + [4**(2*i.bit_count()-8) for i in big]
    eq = np.c_[eq, np.zeros(len(eq), int)]
    ub = np.c_[np.eye(64, dtype=int)[low][:, keep], -np.ones(len(low), int)]
    return gs, low, eq, np.array(val), ub


def rational(values):
    return [Q(float(x)).limit_denominator(10**6) for x in values]


def optimize(gs, low, eq, val, ub):
    from scipy.optimize import linprog
    # This is an outer bound, not an assumption that all PSDs hold.
    c = [0]*(ub.shape[1]-1) + [1]
    lo = linprog(c, A_ub=ub, b_ub=np.zeros(len(low)), A_eq=eq, b_eq=val, method="highs-ds")
    assert lo.success
    # Positive pure-state Gram columns give an inner bound (search only).
    incidence = np.array([[int(j in g) for g in gs] for j in low])
    hi = linprog([0]*len(gs) + [1], A_ub=np.c_[incidence, -np.ones(len(low))],
                 b_ub=np.zeros(len(low)), A_eq=[np.r_[np.ones(len(gs)), 0]],
                 b_eq=[1], method="highs-ds")
    assert hi.success
    print("LP outer, inner, gap", lo.fun, hi.fun, hi.fun-lo.fun,
          "outer max affine residual", abs(lo.eqlin.residual).max(),
          "inner max affine residual", abs(hi.eqlin.residual).max())
    return {"objective": str(rational([hi.fun])[0]),
            "atoms": [[list(g), str(w)] for g, w in zip(gs, rational(hi.x[:-1])) if w],
            "eq_dual": {i: str(x) for i, x in enumerate(rational(lo.eqlin.marginals)) if x},
            "ub_dual": {i: str(x) for i, x in enumerate(rational(lo.ineqlin.marginals)) if x}}


def dual(rec, eq, val, ub):
    # Minimize t over nonnegative (a_keep,t), A x=b, B x<=0.
    y = np.array([Q(rec["eq_dual"].get(str(i), 0)) for i in range(len(eq))], object)
    z = np.array([Q(rec["ub_dual"].get(str(i), 0)) for i in range(len(ub))], object)
    c = np.array([0]*(eq.shape[1]-1) + [1])
    assert max(z) <= 0 and min(c-y@eq-z@ub) >= 0 and y@val == Q(rec["objective"])


def paulis():
    ix = np.arange(8)
    mats = np.zeros((64, 8, 8), complex)
    for u in range(64):
        x, z = u & 7, u >> 3
        mats[u, ix ^ x, ix] = (1j)**((x & z).bit_count()) * (-1)**(COUNT[ix & z] % 2)
    return mats


def verify(rec, mode, nw, cuts, Hcount, Hlow, labels, c1):
    gs, low, eq, val, ub = setup(mode, nw, cuts, Hlow)
    dual(rec, eq, val, ub)
    # Tilt each stabilizer basis ensemble in a high-only Pauli direction.
    # This makes off-diagonal second moments and first moments nontrivial.
    zero = Q(0)
    m = np.full(64, zero, object)
    M = np.full((64,64), zero, object)
    G = M.copy()
    used = set()
    assert sum(Q(w) for _, w in rec["atoms"]) == 1
    for atom, weight in rec["atoms"]:
        g, w = tuple(atom), Q(weight)
        assert g in gs and w > 0
        j = next((i for i in g if i and not nw[1:5,i].any()), None)
        # If all seven labels have a low representative, leave this atom uniform.
        ma = {0: Q(1)}
        if j is not None:
            ma[j] = Q(1,3)
        for u in g:
            m[u] += w*ma.get(u, zero)
            for v in g:
                M[u,v] += w*int(PH[u,v])*ma.get(u^v, zero)
                G[u,v] += w
        used.update(a for i in g for a in labels[i])
    a = M.diagonal()
    assert max(a[low]) == Q(rec["objective"])
    assert not any(m[i] and nw[1:5,i].any() for i in range(64))
    assert not any(a[i] and nw[1:4,i].any() for i in range(64))
    assert np.array_equal(W @ a, 8*a) and np.array_equal(M[0], m)
    assert np.array_equal(G[0], a) and np.array_equal(G.diagonal(), a)
    assert np.array_equal(G.sum(axis=1), 8*a)
    assert not (G @ (Hcount[0] - Hcount[1])).any()
    if mode != "hard18":
        assert not Hlow@a
    assert all(G[i,j] == G[i,i^j] == G[j,i] for i,j in product(range(64),repeat=2))
    assert all(not G[i,j] for i,j in zip(*np.where(PH == 0)))

    nrows = 0
    for mask, coeff in enumerate(cuts):
        k = mask.bit_count()
        if not 5 <= k <= 7:
            continue
        J = np.flatnonzero(coeff)
        for u in J:
            value = sum(int(coeff[v]*PH[u,v])*M[v,u^v] for v in J)
            assert value == 4**(2*k-8)*m[u]
        nrows += len(J)
    # Check every logical entry, not independent pair-by-pair numerical PSD fits.
    add = np.bitwise_xor.outer(np.arange(64), np.arange(64))
    D = PH * M[np.arange(64)[None,:], add]
    C = PH * m[add]
    X = np.block([[C,D],[D.T,G]])
    K = a[add]
    P = paulis()
    omega = np.einsum("uv,uij,vkl->ikjl", M.astype(float), P, P, optimize=True).reshape(64,64)/64
    F = np.eye(64).reshape(8,8,64).swapaxes(0,1).reshape(64,64)
    print("float min eig M/joint/K-G/Omega:", *[np.linalg.eigvalsh(z)[0] for z in (
        M.astype(float), X.astype(float), (K-G).astype(float), omega)])
    print("float swap max residual", abs(F@omega-omega).max())
    measured = [a[i] for i in range(64) for t in labels[i] if t in c1 and a[i]]
    fs = [sum(int(cuts[k,l])*a[l] for l in range(64))-1 for k in range(256)
          if k & 1 and k.bit_count()==4]
    # Quantities here are ensemble *squared* defects, not defects of the mean.
    print("exact: normalizer cut equations", nrows, "max residual 0; classes/physical exceptions",
          len(low), sum(len(labels[i]) for i in low), "nonzero physical exceptions", len(used))
    print("A4, H low mass, cycle mean squared defect", nw[4]@a, Hlow@a, cuts[15]@a-1)
    print("nonzero C1 representative variances, max", len(measured), max(measured, default=0),
          "; nonflat balanced cuts/35, worst mean squared defect", sum(t>0 for t in fs), max(fs))
    print("nonzero nonanchor logical means / nonanchor offdiag M",
          sum(bool(v) for v in m[1:]), sum(bool(M[i,j]) for i in range(1,64) for j in range(1,i)))
    return sorted(a for i in low for a in labels[i])


def main():
    assert __debug__
    nw, cuts, Hcount, Hlow, labels, meta = rows()
    check = "--check" in sys.argv
    data = json.loads(OUT.read_text()) if check else {"chart": meta, "solutions": {}}
    assert meta == data["chart"]
    sys.path.insert(0,str(HERE.parent/"d92ee5fb-323e-4e01-afa9-c546b27d9322"))
    from pauli_rows import census
    with contextlib.redirect_stdout(io.StringIO()):
        c1 = set(map(int, census(False)))
    assert len(c1) == 299140
    for mode in MODES:
        print(mode, flush=True)
        if not check:
            rec = optimize(*setup(mode, nw, cuts, Hlow))
            data["solutions"][mode] = json.loads(json.dumps(rec))
        rec = data["solutions"][mode]
        print("objective", rec["objective"], "positive atoms", len(rec["atoms"]))
        ex = verify(rec, mode, nw, cuts, Hcount, Hlow, labels, c1)
        if check:
            assert rec["physical_exception_labels"] == ex
        else:
            rec["physical_exception_labels"] = ex
    if not check:
        OUT.write_text(json.dumps(data, indent=1) + "\n")
    print("All four exact primal / chart-dual checks pass.")


if __name__ == "__main__":
    main()
