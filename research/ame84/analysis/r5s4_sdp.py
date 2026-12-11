"""r5s4 (round 5, non-existence spike): cubic state-polynomial SDP for AME(n, 2^m), each site = m qubits.

Pure state psi on N = m*n qubits, x_u = <psi|P_u|psi> (Hermitian Paulis P_u, u in F2^{2N}), s(u,v) = +-1 with
P_u P_v = s(u,v) P_{u+v} for commuting u, v.  Pauli-twirl / local-Clifford / S_n invariant moments:
  z(u)   = x_u^2                                (depends on site weight only)
  y(u,v) = s(u,v) x_u x_v x_{u+v}, u,v commuting  (invariant under the triangle S3 {u, v, u+v})
Necessary conditions for a pure state (twirled over G = Paulis x Sp(2m,2)^n x S_n, all valid):
  (T)  bordered Gram of {psi} u {x_u P_u psi}:  [[1, z^T], [z, T]] >= 0,  T_uv = Re x_u x_v <P_u P_v>
  (W)  Gram of {P_u psi (x) P_u psi}:  W_uv = <P_u P_v>^2 = +-z(u+v) (+ commuting, - anticommuting) >= 0
  (P3) x_w * (rho^2 = rho):  sum_{u comm w} y(u,w) = 2^N z(w)
  (M)  pure-state MacWilliams on z; qubit shadow when m = 1
  AME: x_u = 0 for 1 <= site-weight(u) <= floor(n/2).
T and W lie in the centralizer algebra of Sp(2m,2) wr S_n acting on (C^{4^m})^{(x)n}, which is
Sym^n(End_G(C^{4^m})), End_G = M_2 (+) C (+) C (rank-3 per-site scheme for m >= 2).  Its irreducible blocks are
det(B)^j Sym^{n1-2j}(B) * prod_i L_i^{n_i}  (GL_2 Schur-Weyl), read off from the generating function
(sum_t s_t E_t)^{(x)n}; block sizes <= n+1.  Feasibility is decided by max lambda s.t. every block >= lambda I.

Usage: py analysis/r5s4_sdp.py selftest | calib | run n m
"""
from __future__ import annotations
import itertools, math, sys, time, json
import numpy as np

# ---------------------------------------------------------------- polynomials in s0..s5 (dict exponent->coef)
NV = 6


def padd(a, b, c=1.0):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0.0) + c * v
    return r


def pmul(a, b):
    r = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            k = tuple(x + y for x, y in zip(ka, kb))
            r[k] = r.get(k, 0.0) + va * vb
    return r


def lin(coefs):
    return {tuple(1 if i == t else 0 for i in range(NV)): float(c) for t, c in enumerate(coefs) if c != 0}


ONE = {(0,) * NV: 1.0}


def ppow(a, e, cache):
    key = (id(a), e)
    if key not in cache:
        r = ONE
        for _ in range(e):
            r = pmul(r, a)
        cache[key] = r
    return cache[key]


# ---------------------------------------------------------------- per-site structure for m qubits
def site_data(m):
    q = 4 ** m
    els = list(range(q))  # bits: low m = x part, high m = z part

    def symp(a, b):
        ax, az, bx, bz = a & ((1 << m) - 1), a >> m, b & ((1 << m) - 1), b >> m
        return (bin(ax & bz).count("1") + bin(az & bx).count("1")) & 1

    r = q - 1
    c4 = sum(1 for b in els[1:] if b != 1 and symp(1, b) == 0)
    c5 = sum(1 for b in els[1:] if symp(1, b) == 1)
    A5 = np.array([[symp(a, b) for b in els[1:]] for a in els[1:]], float)  # anticommutation graph
    w, V = np.linalg.eigh(A5)
    lam = sorted(set(np.round(w, 8)) - {round(float(c5), 8)})
    comps = [(1.0, -1.0 - l, l) for l in lam]  # (E3, E4, E5) eigenvalues on nontrivial parts
    return dict(m=m, q=q, r=r, c4=c4, c5=c5, comps=comps, symp=symp)


def site_paulis(m):
    """Hermitian Paulis P_a on m qubits, a = x bits (low m) | z bits (high m), P_a = i^{x.z} X^x Z^z."""
    X = np.array([[0, 1], [1, 0]], complex); Z = np.diag([1, -1]).astype(complex); I2 = np.eye(2)
    out = []
    for a in range(4 ** m):
        xb, zb = a & ((1 << m) - 1), a >> m
        M = np.eye(1, dtype=complex)
        for i in range(m):
            f = I2.astype(complex)
            if (xb >> i) & 1: f = f @ X
            if (zb >> i) & 1: f = f @ Z
            M = np.kron(M, f)
        ph = 1j ** (bin(xb & zb).count("1") % 4)
        out.append(ph * M)
    return out


def site_pair_type(sd, a, b):
    if a == 0 and b == 0: return 0
    if a == 0: return 1
    if b == 0: return 2
    if a == b: return 3
    return 5 if sd["symp"](a, b) else 4


def cubic_site_G(sd):
    """G[pi][t] = sum_{(a,b) of type t} f_pi(a,b,a+b) * (P_a P_b / P_{a+b}),  f_pi = Pauli-triple coefficients of the
    permutation operator pi in S3 acting on 3 copies of one site."""
    m = sd["m"]; D = 2 ** m; q = 4 ** m
    P = site_paulis(m)
    perms = list(itertools.permutations(range(3)))
    G = np.zeros((6, 6), complex)
    for ip, pi in enumerate(perms):
        # permutation operator on (C^D)^{x3}: |i0 i1 i2> -> |i_{pi^-1(0)} ...>
        Op = np.zeros((D ** 3, D ** 3))
        for idx in itertools.product(range(D), repeat=3):
            new = [0, 0, 0]
            for slot in range(3):
                new[pi[slot]] = idx[slot]
            Op[(new[0] * D + new[1]) * D + new[2], (idx[0] * D + idx[1]) * D + idx[2]] = 1
        for a in range(q):
            for b in range(q):
                c = a ^ b
                f = np.trace(Op @ np.kron(np.kron(P[a], P[b]), P[c])) / D ** 3
                if abs(f) < 1e-14:
                    continue
                prod = P[a] @ P[b]
                ph = np.trace(prod @ P[c]) / D  # P_a P_b = ph P_c
                G[ip, site_pair_type(sd, a, b)] += f * ph
    return perms, G


def types_ok(sd):
    # pair types: 0 (0,0) 1 (0,b) 2 (a,0) 3 (a,a) 4 commuting distinct 5 anticommuting
    return [True, True, True, True, sd["c4"] > 0, True]


# ---------------------------------------------------------------- blocks
def compositions(n, k):
    if k == 1:
        yield (n,)
        return
    for i in range(n + 1):
        for rest in compositions(n - i, k - 1):
            yield (i,) + rest


def build_blocks(n, sd):
    """Return list of blocks: (label, size, {omega: coef matrix}) with sum_omega tau_omega * C_omega the block."""
    r, c4, c5 = sd["r"], sd["c4"], sd["c5"]
    al, be, ga = lin([1, 0, 0, 0, 0, 0]), lin([0, math.sqrt(r), 0, 0, 0, 0]), lin([0, 0, math.sqrt(r), 0, 0, 0])
    de = lin([0, 0, 0, 1, c4, c5])
    det = padd(pmul(al, de), pmul(be, ga), -1.0)
    Ls = [lin([0, 0, 0, e3, e4, e5]) for (e3, e4, e5) in sd["comps"]]
    cache = {}
    blocks = []
    K = len(Ls)
    for comp in compositions(n, K + 1):
        n1, rest = comp[0], comp[1:]
        tail = ONE
        for L, ni in zip(Ls, rest):
            tail = pmul(tail, ppow(L, ni, cache))
        for j in range(n1 // 2 + 1):
            k = n1 - 2 * j
            pre = pmul(ppow(det, j, cache), tail)
            # Sym^k(B) in orthonormal basis: entry [a,b] = coef of t^a in (al + ga t)^{k-b} (be + de t)^b * sqrt(C(k,b)/C(k,a))
            M = [[None] * (k + 1) for _ in range(k + 1)]
            for b in range(k + 1):
                # univariate in t with poly coefficients
                poly = [ONE]
                for _ in range(k - b):
                    poly = umul(poly, [al, ga])
                for _ in range(b):
                    poly = umul(poly, [be, de])
                for a in range(k + 1):
                    c = poly[a] if a < len(poly) else {}
                    fac = math.sqrt(math.comb(k, b) / math.comb(k, a))
                    M[a][b] = {kk: vv * fac for kk, vv in pmul(c, pre).items()}
            coef = {}
            for a in range(k + 1):
                for b in range(k + 1):
                    for om, v in M[a][b].items():
                        if abs(v) < 1e-13:
                            continue
                        coef.setdefault(om, np.zeros((k + 1, k + 1)))[a, b] += v
            blocks.append(((comp, j), k + 1, coef))
    return blocks


def umul(p, q):
    r = [dict() for _ in range(len(p) + len(q) - 1)]
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] = padd(r[i + j], pmul(a, b))
    return r


# ---------------------------------------------------------------- variables / tau map
def canon(om):
    seen, frontier = {om}, [om]
    while frontier:
        o = frontier.pop()
        for p in ((o[0], o[2], o[1], o[3], o[4], o[5]), (o[0], o[1], o[3], o[2], o[4], o[5])):
            if p not in seen:
                seen.add(p)
                frontier.append(p)
    return min(seen)


def omega_size(om, n, sd):
    val = [1, sd["r"], sd["r"], sd["r"], sd["r"] * sd["c4"], sd["r"] * sd["c5"]]
    mult = math.factorial(n)
    for o in om:
        mult //= math.factorial(o)
    return mult * math.prod(v ** o for v, o in zip(val, om))


def classify(om, n, k):
    """Return ('zero',) | ('z', a) | ('y', canon) for T entry tau_omega."""
    if om[5] % 2:
        return ("zero",)
    wu, wv, ww = n - om[0] - om[1], n - om[0] - om[2], n - om[0] - om[3]
    if wu == 0:
        return ("z", wv)
    if wv == 0 or ww == 0:
        return ("z", wu)
    if any(1 <= w <= k for w in (wu, wv, ww)):
        return ("zero",)
    return ("y", canon(om))


def krawtchouk(n, q, b, a):
    return sum((-1) ** j * (q - 1) ** (b - j) * math.comb(a, j) * math.comb(n - a, b - j) for j in range(0, b + 1))


# ---------------------------------------------------------------- SDP
def assemble(n, m, k=None, use_W=True, use_T=True, use_P3=True, shadow=None, mode="lam", use_C3=True):
    """Numeric data of the SDP in the variable vector v = [A_0..A_n, y_classes] (A_a = Shor-Laflamme, sum A = 2^N).
    Returns dict with psd: list of (label, kind, C[sz*sz, nv]), eq: (Aeq, beq), ineq: (G, h) meaning G v >= h."""
    sd = site_data(m)
    k = n // 2 if k is None else k
    N = m * n
    q = sd["q"]
    ok = types_ok(sd)
    t0 = time.time()
    blocks = build_blocks(n, sd)
    tb = time.time() - t0
    all_oms = set()
    for _, _, coef in blocks:
        all_oms |= set(coef)
    all_oms = {o for o in all_oms if all(ok[t] or o[t] == 0 for t in range(6))}
    kf = k if mode == "lam" else 0
    ycls = sorted({c[1] for o in all_oms for c in [classify(o, n, kf)] if c[0] == "y"})
    yidx = {c: n + 1 + i for i, c in enumerate(ycls)}
    nv = n + 1 + len(ycls)
    Osz = [math.comb(n, a) * (q - 1) ** a for a in range(n + 1)]

    def tau(o):
        c = classify(o, n, kf)
        if c[0] == "zero":
            return None
        if c[0] == "z":
            return (c[1], 1.0 / Osz[c[1]])
        return (yidx[c[1]], 1.0)

    eqA, eqb, inG, inh = [], [], [], []
    e = np.zeros(nv); e[0] = 1; eqA.append(e); eqb.append(1.0)
    for a in range(1, kf + 1):
        e = np.zeros(nv); e[a] = 1; eqA.append(e); eqb.append(0.0)
    for a in range(n + 1):
        e = np.zeros(nv); e[a] = 1; inG.append(e); inh.append(0.0)
    Kr = np.array([[krawtchouk(n, q, b, a) for a in range(n + 1)] for b in range(n + 1)], float)
    for b in range(n + 1):
        e = np.zeros(nv); e[:n + 1] = Kr[b]; e[b] -= 2 ** N; eqA.append(e); eqb.append(0.0)
    if shadow is None:
        shadow = (m == 1)
    if shadow:
        for b in range(n + 1):
            e = np.zeros(nv); e[:n + 1] = [(-1) ** a * Kr[b, a] for a in range(n + 1)]; inG.append(e); inh.append(0.0)
    if use_P3:
        for a in range(kf + 1, n + 1):
            e = np.zeros(nv)
            for o in all_oms:
                if n - o[0] - o[2] != a or o[5] % 2:
                    continue
                t = tau(o)
                if t is None:
                    continue
                e[t[0]] += omega_size(o, n, sd) * t[1]
            e[a] -= 2 ** N
            eqA.append(e); eqb.append(0.0)
    if use_C3:
        perms, Gs = cubic_site_G(sd)
        rng = np.random.default_rng(12345)
        oms_c = [o for o in sorted(all_oms) if o[5] % 2 == 0 and tau(o) is not None]
        npts = 3 * len(oms_c) + 50
        comp = {pi: i for i, pi in enumerate(perms)}
        gens = [(1, 0, 2), (1, 2, 0)]
        rows_ = []
        for sg in gens:
            # left multiplication sigma*pi permutes the 6 variables
            perm_idx = [comp[tuple(sg[pi[t]] for t in range(3))] for pi in perms]
            Pm = rng.uniform(-1, 1, size=(npts, 6))
            for Pv in (Pm, Pm[:, perm_idx]):
                pass
            H1 = Pm @ Gs                       # H_t(p) for each point
            H2 = Pm[:, perm_idx] @ Gs           # H_t(sigma p)
            R = np.zeros((npts, nv), complex)
            for o in oms_c:
                t = tau(o)
                mult = math.factorial(n) / math.prod(math.factorial(x) for x in o)
                val = np.prod(H1 ** np.array(o), axis=1) - np.prod(H2 ** np.array(o), axis=1)
                R[:, t[0]] += mult * t[1] * val
            rows_.append(R.real); rows_.append(R.imag)
        R = np.vstack(rows_)
        cn = np.abs(R).max(0); cn[cn == 0] = 1
        U, S_, Vt = np.linalg.svd(R / cn, full_matrices=False)
        rk = int((S_ > S_[0] * 1e-9).sum()) if S_.size else 0
        for i in range(rk):
            eqA.append(Vt[i] * cn); eqb.append(0.0)
        c3_rank = rk
    else:
        c3_rank = 0
    triv = ((n,) + (0,) * len(sd["comps"]), 0)
    psd = []
    for lab, sz, coef in blocks:
        oms = [o for o in coef if o in all_oms]
        if not oms:
            continue
        if use_T:
            C = np.zeros((sz, sz, nv))
            for o in oms:
                t = tau(o)
                if t is not None:
                    C[:, :, t[0]] += coef[o] * t[1]
            if lab == triv:
                Cb = np.zeros((sz + 1, sz + 1, nv))
                Cb[1:, 1:] = C
                Cb[0, 0, 0] = 1.0
                for a in range(n + 1):
                    Cb[0, 1 + a, a] = Cb[1 + a, 0, a] = 1.0 / math.sqrt(Osz[a])
                C = Cb
            if np.abs(C).max() > 0:
                psd.append((lab, "T", C))
        if use_W:
            C = np.zeros((sz, sz, nv))
            for o in oms:
                wwt = n - o[0] - o[3]
                C[:, :, wwt] += coef[o] * (-1 if o[5] % 2 else 1) / Osz[wwt]
            psd.append((lab, "W", C))
    return dict(n=n, m=m, k=k, kf=kf, N=N, nv=nv, ycls=ycls, Osz=Osz, psd=psd,
                eq=(np.array(eqA), np.array(eqb)), ineq=(np.array(inG), np.array(inh)), build_s=tb, c3_rank=c3_rank,
                tau=tau, all_oms=all_oms, sd=sd)


def scale_problem(P, ref=None):
    """Column scaling sc (v = sc * vhat) and per-block diagonal congruence; returns scaled copies."""
    nv = P["nv"]
    colmax = np.full(nv, 1e-300)
    for _, _, C in P["psd"]:
        colmax = np.maximum(colmax, np.abs(C).reshape(-1, nv).max(0))
    sc = 1.0 / colmax
    sc[colmax <= 1e-299] = 1.0
    psd = []
    for lab, kind, C in P["psd"]:
        Cs = C * sc
        dg = np.abs(np.einsum("iij->ij", Cs)).max(1)
        d = np.where(dg > 0, 1.0 / np.sqrt(np.maximum(dg, 1e-300)), 1.0)
        Cs = Cs * d[:, None, None] * d[None, :, None]
        Cs = Cs / np.abs(Cs).max()
        Cs = 0.5 * (Cs + Cs.transpose(1, 0, 2))
        psd.append((lab, kind, Cs))
    def rows(M, b):
        M = M * sc
        r = np.abs(M).max(1); r[r == 0] = 1
        return M / r[:, None], b / r
    return sc, psd, rows(*P["eq"]), rows(*P["ineq"])


def solve(n, m, k=None, use_W=True, use_T=True, use_P3=True, shadow=None, solver="CLARABEL", verbose=False,
          mode="lam", return_problem=False, use_C3=True):
    """mode="lam": AME constraints imposed, maximise lambda (feasible iff lambda* = 0, blocks are singular).
    mode="minA": no AME zeros forced; minimise sum_{a=1..k} A_a with all blocks PSD (AME exists => 0)."""
    import cvxpy as cp
    import scipy.sparse as sp
    P = assemble(n, m, k, use_W, use_T, use_P3, shadow, mode, use_C3)
    sc, psd, (Ae, be), (G, h) = scale_problem(P)
    nv, k = P["nv"], P["k"]
    v = cp.Variable(nv)
    lam = cp.Variable()
    cons = [Ae @ v == be, G @ v >= h]
    for lab, kind, C in psd:
        sz = C.shape[0]
        M = sp.csr_matrix(C.reshape(sz * sz, nv))
        X = cp.reshape(M @ v, (sz, sz), order="C")
        cons.append(0.5 * (X + X.T) >> lam * np.eye(sz))
    if mode == "lam":
        cons.append(lam <= 1)
        prob = cp.Problem(cp.Maximize(lam), cons)
    else:
        cons.append(lam == 0)
        prob = cp.Problem(cp.Minimize(sum(sc[a] * v[a] for a in range(1, k + 1))), cons)
    t1 = time.time()
    try:
        prob.solve(solver=solver, verbose=verbose)
    except Exception as e:  # noqa
        return dict(n=n, m=m, status="error:" + str(e)[:80])
    A = None if v.value is None else [float(x) for x in (sc * v.value)[:n + 1]]
    res = dict(n=n, m=m, k=k, mode=mode, solver=solver, status=prob.status,
               obj=None if prob.value is None else float(prob.value),
               lam=None if lam.value is None else float(lam.value),
               nblocks=len(psd), ny=len(P["ycls"]), c3_rank=P["c3_rank"], build_s=round(P["build_s"], 2), solve_s=round(time.time() - t1, 2), A=A)
    if return_problem:
        res["_P"] = (P, sc, psd, prob, v, cons)
    return res


# ---------------------------------------------------------------- self tests
def explicit_check(n, m, seed=0):
    """Compare block spectra with an explicit centralizer matrix sum tau_omega M_omega (random symmetric tau)."""
    sd = site_data(m)
    q = sd["q"]
    rng = np.random.default_rng(seed)
    symp = sd["symp"]

    def ptype(a, b):
        if a == 0 and b == 0: return 0
        if a == 0: return 1
        if b == 0: return 2
        if a == b: return 3
        return 5 if symp(a, b) else 4
    PT = np.array([[ptype(a, b) for b in range(q)] for a in range(q)])
    idx = list(itertools.product(range(q), repeat=n))
    oms = {}
    vals = {}
    M = np.zeros((len(idx), len(idx)))
    for i, u in enumerate(idx):
        for j, v in enumerate(idx):
            cnt = [0] * 6
            for a, b in zip(u, v):
                cnt[PT[a, b]] += 1
            o = tuple(cnt)
            if o not in vals:
                c = canon(o)
                # symmetric under swap: make value depend on swap-class
                key = min(o, (o[0], o[2], o[1], o[3], o[4], o[5]))
                vals.setdefault(key, rng.normal())
                vals[o] = vals[key]
            M[i, j] = vals[o]
    ev = np.sort(np.linalg.eigvalsh(M))
    blocks = build_blocks(n, sd)
    bev = []
    for lab, sz, coef in blocks:
        B = sum(coef[o] * vals.get(o, 0.0) for o in coef)
        if isinstance(B, (int, float)):
            continue
        bev.extend(np.linalg.eigvalsh(0.5 * (B + B.T)))
    bev = np.array(sorted(set(np.round(bev, 6))))
    evs = np.array(sorted(set(np.round(ev, 6))))
    ok = len(bev) == len(evs) and np.allclose(bev, evs, atol=1e-5)
    print(f"explicit check n={n} m={m}: dim={len(idx)} distinct eig explicit={len(evs)} blocks={len(bev)} match={ok}")
    return ok


def stabilizer_moments(n, m, gens):
    """Twirled (z, y) of a stabilizer state given N generator rows (binary symplectic, per-qubit x|z)."""
    N = m * n
    G = np.array(gens, dtype=np.int64) % 2
    els = np.array(list(itertools.product([0, 1], repeat=N)), dtype=np.int64) @ G % 2  # 2^N stabilizer vectors
    return els


def soundness(n, m, seed=0):
    """Random pure state on n sites of m qubits: twirled moments must satisfy every constraint (mode minA, no AME)."""
    rng = np.random.default_rng(seed)
    P = assemble(n, m, mode="minA")
    sd = P["sd"]; N = m * n; q = 4 ** m
    psi = rng.normal(size=2 ** N) + 1j * rng.normal(size=2 ** N); psi /= np.linalg.norm(psi)
    Ps = site_paulis(m)
    labels = list(itertools.product(range(q), repeat=n))
    x = np.zeros(len(labels))
    mats = {}
    for i, lab in enumerate(labels):
        M = np.eye(1, dtype=complex)
        for a in lab:
            M = np.kron(M, Ps[a])
        mats[lab] = M
        x[i] = (psi.conj() @ M @ psi).real
    lidx = {lab: i for i, lab in enumerate(labels)}
    acc, cnt = {}, {}
    for i, u in enumerate(labels):
        for j, v in enumerate(labels):
            cnt_t = [0] * 6
            for a, b in zip(u, v):
                cnt_t[site_pair_type(sd, a, b)] += 1
            o = tuple(cnt_t)
            if o[5] % 2:
                continue
            w = tuple(a ^ b for a, b in zip(u, v))
            sgn = (np.trace(mats[u] @ mats[v] @ mats[w]) / 2 ** N).real
            val = sgn * x[i] * x[j] * x[lidx[w]]
            acc[o] = acc.get(o, 0.0) + val; cnt[o] = cnt.get(o, 0) + 1
    vvec = np.zeros(P["nv"])
    wt = np.array([sum(1 for a in lab if a) for lab in labels])
    for a in range(n + 1):
        vvec[a] = (x[wt == a] ** 2).sum()
    for o, s_ in acc.items():
        t = P["tau"](o)
        if t is not None and t[0] > n:
            vvec[t[0]] = s_ / cnt[o]
    Ae, be = P["eq"]; G, h = P["ineq"]
    eqres = np.abs(Ae @ vvec - be) / (np.abs(Ae) @ np.abs(vvec) + 1e-12)
    gmax = max([1e-300] + [np.abs(C @ vvec).max() for _, _, C in P["psd"]])
    mineig = min([1.0]+[np.linalg.eigvalsh(0.5 * (C @ vvec + (C @ vvec).T)).min() / gmax
                 for _, _, C in P["psd"]])
    rows=Ae @ vvec - be
    print("eq rows resid:", np.round(rows,6), "A=", np.round(vvec[:n+1],4))
    for lab,kind,C in P["psd"]:
        X=C@vvec; e=np.linalg.eigvalsh(0.5*(X+X.T)).min()
        if e < -1e-10*max(1e-300,np.abs(X).max()): print("  neg block",lab,kind,"min eig",e,"max|X|",np.abs(X).max(),"diag",np.round(np.diag(X),8))
    print(f"soundness n={n} m={m}: max rel eq residual {eqres.max():.2e}  min ineq {(G @ vvec - h).min():.2e}  "
          f"min rel block eig {mineig:.2e}  c3_rank={P['c3_rank']}  (all should be ~0 / >= -1e-12)")


def selftest():
    ok = explicit_check(2, 1) and explicit_check(3, 1) and explicit_check(2, 2)
    print("block explicit checks:", ok)
    for (n, m) in [(3, 1), (4, 1), (5, 1), (2, 2)]:
        soundness(n, m)


def run_case(n, m, **kw):
    res = solve(n, m, **kw)
    print(json.dumps({k: (v if k != "A" else (None if v is None else [round(x, 4) for x in v])) for k, v in res.items()}))
    return res


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "calib"
    if cmd == "selftest":
        selftest()
    elif cmd == "calib":
        for (n, m) in [(4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (4, 2), (5, 2), (6, 2)]:
            run_case(n, m)
    elif cmd == "ablate":
        n, m = int(sys.argv[2]), int(sys.argv[3])
        for kw in [dict(use_W=False, use_P3=False), dict(use_W=True, use_T=False, use_P3=False),
                   dict(use_W=False), dict(use_P3=False), dict()]:
            print(kw, end=" ")
            run_case(n, m, **kw)
    elif cmd == "minA":
        cases = [(4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (4, 2), (5, 2), (6, 2)] if len(sys.argv) < 4 else [(int(sys.argv[2]), int(sys.argv[3]))]
        for (n, m) in cases:
            for kw in [dict(use_W=False, use_T=False, use_P3=False, use_C3=False), dict(use_T=False, use_P3=False, use_C3=False),
                       dict(use_C3=False), dict(use_T=False, use_P3=False), dict(use_W=False), dict()]:
                print(kw, end=" ")
                run_case(n, m, mode="minA", **kw)
    elif cmd == "gate":
        # gate: negatives AME(4,2), AME(7,2)=((7,1,4))_2, AME(8,2) must have min sum_{a<=k} A_a > 0; positives ~ 0
        out = []
        for (n, m, exists) in [(4, 1, False), (7, 1, False), (8, 1, False), (5, 1, True), (6, 1, True),
                               (4, 2, True), (5, 2, True), (6, 2, True), (8, 2, None)]:
            for solver in ("CLARABEL", "SCS"):
                for kw in (dict(use_W=False, use_T=False, use_P3=False, use_C3=False), dict()):
                    r = solve(n, m, mode="minA", solver=solver, **kw)
                    r.update(exists=exists, level="LP" if kw else "cubic-SDP")
                    print(json.dumps({k: v for k, v in r.items() if k != "A"}))
                    out.append(r)
        import pathlib
        pathlib.Path("certify").mkdir(exist_ok=True)
        json.dump(out, open("certify/r5s4_sdp_gate.json", "w"), indent=1)
    elif cmd == "run":
        run_case(int(sys.argv[2]), int(sys.argv[3]))
