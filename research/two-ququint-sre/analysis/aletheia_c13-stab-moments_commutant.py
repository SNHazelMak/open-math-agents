"""Round c13-stab-moments, script 1: the Clifford commutant Sigma_{t,t}(F_5) for t = 3, 4 and its invariants.

EXACT part (pure integer arithmetic over F_5):
  * enumerate Sigma_{t,t} = {T <= F_5^{2t} : dim T = t, T totally isotropic for q(x,y) = x.x - y.y, 1_{2t} in T}
    (Gross-Nezami-Walter, CMP 385 (2021), Def. 4.1) via Lagrangians of 1^perp/<1>; check |Sigma_{t,t}| = prod_{k=0}^{t-2}(5^k+1);
  * split into graphs of stochastic orthogonal O (O 1 = 1, O^T O = I) and code types (defect N = {x : (x,0) in T} != 0);
  * classify S_t x S_t double cosets (the value <psi^{(x)t}|R(T)|psi^{(x)t}> depends only on the double coset);
  * for each T compute the single-qudit Weyl kernel kappa_T(a,b) = tr(r(T) (D_{a_1,b_1} (x) ... (x) D_{a_t,b_t})),
    D_{a,b} = w^{3ab} X^a Z^b, in the coordinates u = y - x, s = x + y: kappa_T(a,b) = sum_{s : (a,s) in T'} w^{3 b.s};
    we verify exactly that supp kappa_T = U x K^perp with |kappa_T| = |K| on it, K = {s : (0,s) in T'}, U = pi_u(T').
NUMERICAL CHECK part (float64, labelled as such; tolerance 1e-9): for random two-ququint psi
  * sum over the 3900 stabilizer states of |<S|psi>|^{2t} equals (1/Z) sum_T <R(T)>, 3900/Z = 1/5 (t=3), 1/250 (t=4);
  * identify each double-coset value with explicit invariants (1, M3 = sum_w t_w^3/25, P, C = (1/25) sum_z d(z)d(2z)d(3z)d(4z), Y).
Run (from research/two-ququint-sre):  py analysis/aletheia_c13-stab-moments_commutant.py
"""
import itertools
import time

import numpy as np

p = 5
INV = {1: 1, 2: 3, 3: 2, 4: 4}


def rref(rows, ncols):
    m = [list(r) for r in rows]
    piv = []
    r = 0
    for c in range(ncols):
        k = next((i for i in range(r, len(m)) if m[i][c] % p), None)
        if k is None:
            continue
        m[r], m[k] = m[k], m[r]
        iv = INV[m[r][c] % p]
        m[r] = [(v * iv) % p for v in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] % p:
                f = m[i][c]
                m[i] = [(a - f * b) % p for a, b in zip(m[i], m[r])]
        piv.append(c)
        r += 1
    return tuple(tuple(x) for x in m[:r])


def span(basis, n):
    out = set()
    for co in itertools.product(range(p), repeat=len(basis)):
        out.add(tuple(sum(c * b[i] for c, b in zip(co, basis)) % p for i in range(n)))
    return out


def sigma(t):
    """All T in Sigma_{t,t}(F_5) as sorted tuples of their 5^t elements (x_1..x_t, y_1..y_t)."""
    n = 2 * t
    one = (1,) * n
    allv = np.array(list(itertools.product(range(p), repeat=n)), dtype=np.int64)
    sign = np.array([1] * t + [-1] * t)
    iso = (((allv * allv) @ sign) % p == 0) & ((allv @ sign) % p == 0)
    vecs = allv[iso]
    # Grow totally isotropic subspaces containing 1 up to dimension t, deduplicated by RREF.
    level = {rref([one], n)}
    for _ in range(t - 1):
        nxt = set()
        for B in level:
            Bm = np.array(B) * sign
            cand = vecs[((vecs @ Bm.T) % p == 0).all(axis=1)]
            covered = set(span(B, n))
            for v in map(tuple, cand.tolist()):
                if v in covered:
                    continue
                R = rref(list(B) + [v], n)
                nxt.add(R)
                covered |= span(R, n)
        level = nxt
    return [tuple(sorted(span(B, n))) for B in sorted(level)]


def classify(T, t):
    defect = [e[:t] for e in T if all(v == 0 for v in e[t:]) and any(e[:t])]
    if defect:
        return "code", None
    O = [[0] * t for _ in range(t)]
    for j in range(t):
        y = tuple(1 if i == j else 0 for i in range(t))
        x = next(e[:t] for e in T if e[t:] == y)
        for i in range(t):
            O[i][j] = x[i]
    return "graph", tuple(tuple(r) for r in O)


def act(T, t, pi, sg):
    return tuple(sorted(tuple(e[pi[i]] for i in range(t)) + tuple(e[t + sg[i]] for i in range(t)) for e in T))


def double_cosets(Ts, t):
    index = {T: k for k, T in enumerate(Ts)}
    perms = list(itertools.permutations(range(t)))
    cls = [-1] * len(Ts)
    reps = []
    for k, T in enumerate(Ts):
        if cls[k] >= 0:
            continue
        c = len(reps)
        reps.append(k)
        for pi in perms:
            for sg in perms:
                cls[index[act(T, t, pi, sg)]] = c
    return cls, reps


def kernel_structure(T, t):
    """Exact check: kappa_T(a,b) = |K| w^{3 b.s_a} on U x K^perp and 0 elsewhere."""
    Tp = {tuple((e[t + i] - e[i]) % p for i in range(t)) + tuple((e[i] + e[t + i]) % p for i in range(t)) for e in T}
    K = {e[t:] for e in Tp if not any(e[:t])}
    U = {e[:t] for e in Tp}
    # (x,y) -> (y-x, x+y) is invertible (2 is a unit), so T' is a t-dim subspace; each nonempty fibre
    # {s : (a,s) in T'} is a coset of K, hence sum_{s in fibre} w^{3 b.s} = |K| w^{3 b.s_a} [b in K^perp].
    ok = len(Tp) == len(T)
    for a in U:
        fib = [e[t:] for e in Tp if e[:t] == a]
        s0 = fib[0]
        ok &= {tuple((s[i] - s0[i]) % p for i in range(t)) for s in fib} == K
    ok &= len(U) * len(K) == len(T)
    return ok, len(U), len(K), U, K


# ----------------------------------------------------------------- numerics
W = np.exp(2j * np.pi / p)


def D1(a, b):
    X = np.roll(np.eye(p), 1, axis=0)
    Z = np.diag(W ** np.arange(p))
    return W ** ((3 * a * b) % p) * np.linalg.matrix_power(X, a % p) @ np.linalg.matrix_power(Z, b % p)


def D2(z):
    a1, a2, b1, b2 = z
    return np.kron(D1(a1, b1), D1(a2, b2))


def symp(z, w):
    return (w[0] * z[2] + w[1] * z[3] - z[0] * w[2] - z[1] * w[3]) % p


def lagrangians():
    pts = [z for z in itertools.product(range(p), repeat=4) if any(z)]
    seen = set()
    out = []
    for z in pts:
        for w in pts:
            if symp(z, w) == 0:
                B = rref([z, w], 4)
                if len(B) == 2 and B not in seen:
                    seen.add(B)
                    out.append(B)
    return out


def stab_bases(Ls, rng):
    bases = []
    for B in Ls:
        H = D2(B[0]) + (1.7 * np.exp(0.3j)) * D2(B[1])
        _, V = np.linalg.eig(H)
        V, _ = np.linalg.qr(V)
        bases.append(V)
    return bases


def rT_value(T, t, psi):
    """<psi^{(x)t}| R(T) |psi^{(x)t}> for two qudits, R(T) = r(T)^{(x)2}."""
    E = np.array(T)
    Psi = psi.reshape(p, p)
    out = np.ones((len(E), len(E)), dtype=complex)
    for i in range(t):
        x, y = E[:, i], E[:, t + i]
        out *= np.conj(Psi[x[:, None], x[None, :]]) * Psi[y[:, None], y[None, :]]
    return out.sum()


def phase_point_values(psi):
    """t_w = <psi|R_w|psi>, R_{(a,b)}|x> = w^{2 b.(a-x)} |2a-x>, w = (a,b) in F_5^2 x F_5^2."""
    pts = list(itertools.product(range(p), repeat=2))
    Psi = psi.reshape(p, p)
    vals = []
    for a in pts:
        for b in pts:
            s = 0
            for x in pts:
                y = ((2 * a[0] - x[0]) % p, (2 * a[1] - x[1]) % p)
                ph = W ** ((2 * (b[0] * (a[0] - x[0]) + b[1] * (a[1] - x[1]))) % p)
                s += np.conj(Psi[y]) * ph * Psi[x]
            vals.append(s)
    return np.array(vals)


def char_d(psi):
    return {z: np.vdot(psi, D2(z) @ psi) for z in itertools.product(range(p), repeat=4)}


def main():
    t0 = time.process_time()
    print("== EXACT: Sigma_{t,t}(F_5) ==")
    data = {}
    for t in (3, 4):
        Ts = sigma(t)
        expect = int(np.prod([p ** k + 1 for k in range(t - 1)]))
        kinds = [classify(T, t) for T in Ts]
        ncode = sum(k == "code" for k, _ in kinds)
        cls, reps = double_cosets(Ts, t)
        print(f"t={t}: |Sigma|={len(Ts)} (expected prod(5^k+1)={expect}); graphs={len(Ts)-ncode}, code types={ncode}")
        assert len(Ts) == expect
        allok = True
        for c, r in enumerate(reps):
            members = [k for k in range(len(Ts)) if cls[k] == c]
            kind, O = kinds[r]
            oks = [kernel_structure(Ts[k], t) for k in members]
            allok &= all(o[0] for o in oks)
            dims = sorted({(o[1], o[2]) for o in oks})
            desc = kind
            if kind == "graph":
                fix = sum(1 for x in itertools.product(range(p), repeat=t)
                          if all(sum(O[i][j] * x[j] for j in range(t)) % p == x[i] for i in range(t)))
                desc += f" O={O} |Fix O|={fix}"
            else:
                N = sorted(e[:t] for e in Ts[r] if not any(e[t:]) and any(e[:t]))
                desc += f" defect N contains {N[0]}"
            print(f"  class {c}: size {len(members)}; {desc}; (|U|,|K|) = {dims}")
        print(f"  kernel structure supp kappa_T = U x K^perp, |kappa_T| = |K| exactly: {allok}")
        assert allok
        data[t] = (Ts, cls, reps)
    print(f"exact part CPU {time.process_time()-t0:.1f}s")

    print("== NUMERICAL CHECK (float64): GNW identity and class values ==")
    rng = np.random.default_rng(13)
    Ls = lagrangians()
    assert len(Ls) == 156
    bases = stab_bases(Ls, rng)
    for trial in range(3):
        psi = rng.normal(size=25) + 1j * rng.normal(size=25)
        psi /= np.linalg.norm(psi)
        probs = np.array([np.abs(V.conj().T @ psi) ** 2 for V in bases])  # 156 x 25
        assert np.allclose(probs.sum(axis=1), 1)
        d = char_d(psi)
        P = sum(abs(v) ** 4 for v in d.values()) / 25
        tw = phase_point_values(psi)
        assert abs(tw.imag).max() < 1e-12
        tw = tw.real
        M3 = (tw ** 3).sum() / 25
        C = sum(d[z] * d[tuple(2 * c % p for c in z)] * d[tuple(3 * c % p for c in z)] * d[tuple(4 * c % p for c in z)]
                for z in d) / 25
        print(f"trial {trial}: sum t_w={tw.sum():.12f} sum t_w^2={(tw**2).sum():.12f} sum t_w^4/25-P={(tw**4).sum()/25-P:.2e}")
        for t in (3, 4):
            Ts, cls, reps = data[t]
            vals = np.array([rT_value(T, t, psi) for T in Ts])
            lhs = (probs ** t).sum()
            Z = 25 * np.prod([p ** k + 25 for k in range(t - 1)])
            rhs = 3900 / Z * vals.sum()
            print(f"  t={t}: sum_S |<S|psi>|^{2*t} = {lhs:.12f}; (3900/Z) sum_T <R(T)> = {rhs.real:.12f} (imag {rhs.imag:.1e}); 3900/Z = {3900/Z}")
            assert abs(lhs - rhs) < 1e-9
            for c in range(len(reps)):
                v = vals[np.array(cls) == c]
                assert np.ptp(v.real) < 1e-9 and np.ptp(v.imag) < 1e-9
                ref = {"1": 1, "M3": M3, "P": P, "C": C}
                hit = [k for k, x in ref.items() if abs(v[0] - x) < 1e-9]
                print(f"    class {c}: value {v[0].real:+.12f}{v[0].imag:+.1e}i  = {hit if hit else 'NEW (Y)'}")
            if t == 3:
                print(f"    check (6/5)(1+M3) = {1.2*(1+M3):.12f}")
    print(f"total CPU {time.process_time()-t0:.1f}s")


if __name__ == "__main__":
    main()
