"""Encoded-slice search around the exact 2*sqrt(3)-3 construction (team code, run 427f0a7b).

Phase 1: minimise max cut error over the whole 8-dim logical space of psi*'s stabilizer code
         (13 signed generators on 16 qubits = 8 ququarts, from notes/aletheia/36426e0b.../model.py).
Phase 2: random walk over neighbouring codes (replace one generator by an independent Pauli that
         commutes with the other twelve), logical minimax for each.
Phase 3: any logical state below 2*sqrt(3)-3 (or below the incumbent) is released to the full
         65536-dim space by L-BFGS on a log-sum-exp of the 35 squared cut errors.

Cut errors in a code: f_C = e_C^2 = sum over nonidentity Hermitian Paulis P supported on C that commute
with every generator of <P>^2 (all other Paulis have zero expectation). For v in the code, <P> = v^+ L_P v
with L_P = E^+ P E (8x8). Exact: sign/twist changes and party permutations of a code are local-unitary
or cut-set symmetries, so only changes of the stabilizer group itself give new logical minimax values.

Usage: python -B code_slice.py [--minutes 44] [--seed 1] [--smoke]
Writes in this folder only: best_state.npy, progress.log, codes.jsonl, summary.json.
"""
import os
import sys
import json
import time
import argparse
from itertools import combinations
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from engine.core import Problem  # noqa: E402

C_STAR = 2 * np.sqrt(3) - 3
SHAPE = (4,) * 8
CUTS = [c for c in combinations(range(8), 4) if 0 in c]
GENS0 = [(0, 12699, 2), (0, 39729, 2), (4097, 2430, 2), (68, 18224, 2), (10, 7217, 2),
         (49155, 217, 3), (43010, 6647, 2), (33795, 261, 3), (41474, 6180, 2),
         (41220, 22053, 1), (8320, 18480, 0), (32800, 135, 2), (40980, 2214, 3)]
PAR = np.array([bin(i).count("1") % 2 for i in range(65536)], dtype=np.int8)
IDX = np.arange(65536)
PROB = Problem(8, 4)


def pc(x):
    return bin(x).count("1")


# ---------- Pauli / stabilizer algebra (X^a Z^b, 16-bit masks, site j = bits 2*(7-j), 2*(7-j)+1) ----------
def apply_pauli(a, b, S):
    """(X^a Z^b S)[y] = (-1)^{b.(y^a)} S[y^a]; S is (65536,) or (65536, m)."""
    src = IDX ^ a
    sg = 1 - 2 * PAR[b & src].astype(np.float64)
    out = S[src]
    return out * (sg[:, None] if S.ndim == 2 else sg)


def commute(p, q):
    return (pc(p[0] & q[1]) + pc(p[1] & q[0])) % 2 == 0


def sym_vec(a, b):
    return (a << 16) | b


def gf2_rank(rows):
    rows = [r for r in rows if r]
    rank = 0
    while rows:
        p = max(rows)
        k = p.bit_length() - 1
        rows = [r ^ p if (r >> k) & 1 else r for r in rows if r != p]
        rows = [r for r in rows if r]
        rank += 1
    return rank


def kernel(rows, n):
    a = list(map(int, rows)); k = 0; piv = []
    for i in range(n):
        j = next((j for j in range(k, len(a)) if (a[j] >> i) & 1), None)
        if j is None:
            continue
        a[j], a[k] = a[k], a[j]
        for j in range(len(a)):
            if j != k and (a[j] >> i) & 1:
                a[j] ^= a[k]
        piv.append(i); k += 1
    return [(1 << i) + sum(((a[j] >> i) & 1) << p for j, p in enumerate(piv)) for i in range(n) if i not in piv]


def span(rows):
    v = [0]
    for r in rows:
        v += [x ^ r for x in v]
    return v


def site_support(a, b):
    m = a | b
    return frozenset(j for j in range(8) if (m >> (2 * (7 - j))) & 3)


def normalizer_on(gens, c):
    """All (a,b) supported on sites c commuting with every generator."""
    bits = [2 * (7 - i) + j for i in c for j in range(2)]
    n = len(bits)

    def compact(z):
        return sum(((z >> k) & 1) << j for j, k in enumerate(bits))

    def lift(z):
        return sum(((z >> j) & 1) << k for j, k in enumerate(bits))
    # (a,b) commutes with (A,B) iff a.B + b.A = 0: row = compact(B) | compact(A) << n acting on (a | b<<n)
    rows = [compact(B) | (compact(A) << n) for A, B, _ in gens]
    return [(lift(p & ((1 << n) - 1)), lift(p >> n)) for p in span(kernel(rows, 2 * n))]


def centralizer(gens):
    """Basis of all 32-bit symplectic vectors commuting with every generator."""
    rows = [(B) | (A << 16) for A, B, _ in gens]
    return [((p & 0xFFFF), (p >> 16)) for p in kernel(rows, 32)]


def min_stab_weight(gens, cap=4):
    """Smallest site weight of a nonidentity stabilizer element (only checked up to 2^len elements)."""
    best = 9
    elems = [(0, 0)]
    for a, b, _ in gens:
        elems += [(x ^ a, y ^ b) for x, y in elems]
    for a, b in elems[1:]:
        w = len(site_support(a, b))
        if w < best:
            best = w
            if best <= 1:
                break
    return best


def code_basis(gens, rng):
    S = rng.normal(size=(65536, 11)) + 1j * rng.normal(size=(65536, 11))
    for _ in range(2):
        for a, b, k in gens:
            S = 0.5 * (S + (1j) ** (-k) * apply_pauli(a, b, S))
    u, sv, _ = np.linalg.svd(S, full_matrices=False)
    r = int((sv > 1e-6 * sv[0]).sum())
    return u[:, :r], r


def cut_operators(gens, E):
    """Unique logical matrices L_P and weight matrix W[cut, P] (multiplicities)."""
    mats = []; keys = {}; lists = []
    for c in CUTS:
        ids = []
        for a, b in normalizer_on(gens, c):
            if not (a or b):
                continue
            h = (1j) ** pc(a & b)
            L = E.conj().T @ (h * apply_pauli(a, b, E))
            L = 0.5 * (L + L.conj().T)
            key = np.round(L, 9).tobytes()
            kn = np.round(-L, 9).tobytes()
            if key in keys:
                i = keys[key]
            elif kn in keys:
                i = keys[kn]
            else:
                i = len(mats); mats.append(L); keys[key] = i
            ids.append(i)
        lists.append(ids)
    W = np.zeros((len(CUTS), len(mats)))
    for i, ls in enumerate(lists):
        np.add.at(W[i], ls, 1)
    return np.array(mats), W


# ---------- logical minimax ----------
def logical_errs(R, W, v):
    v = v / np.linalg.norm(v)
    m = np.einsum('i,pij,j->p', v.conj(), R, v).real
    return np.sqrt(np.maximum(W @ (m * m), 0))


def logical_minimax(R, W, rng, restarts, x0s=()):
    k = R.shape[1]

    def fg(p):
        x = p[:k] + 1j * p[k:2 * k]
        b = R @ x
        l = (b @ x.conj()).real
        f = W @ (l * l)
        v = (W * (4 * l)) @ b
        return p[-1] - f, np.c_[-v.real, -v.imag, np.ones(len(W))]
    best = (np.inf, None)
    starts = [np.r_[x.real, x.imag] for x in x0s] + [rng.normal(size=2 * k) for _ in range(restarts)]
    vals = []
    for v in starts:
        v = v / np.linalg.norm(v)
        try:
            res = minimize(lambda x: x[-1], np.r_[v, 1.0], jac=lambda x: np.r_[np.zeros(2 * k), 1], method='SLSQP',
                           constraints=[dict(type='eq', fun=lambda p: p[:2 * k] @ p[:2 * k] - 1,
                                             jac=lambda p: np.r_[2 * p[:2 * k], 0]),
                                        dict(type='ineq', fun=lambda p: fg(p)[0], jac=lambda p: fg(p)[1])],
                           options=dict(ftol=1e-14, maxiter=400))
            p = res.x
        except Exception:
            continue
        x = p[:k] + 1j * p[k:2 * k]
        if not np.all(np.isfinite(x)) or np.linalg.norm(x) == 0:
            continue
        e = logical_errs(R, W, x).max()
        vals.append(e)
        if e < best[0]:
            best = (e, x / np.linalg.norm(x))
    return best[0], best[1], vals


# ---------- full-space release ----------
def full_value_grad(psi, beta):
    nrm = np.linalg.norm(psi)
    s = psi / nrm
    fs = np.empty(len(PROB.cuts)); gs = []
    for i, cut in enumerate(PROB.cuts):
        M = PROB.flatten(s.reshape(SHAPE), cut)
        rho = M @ M.conj().T
        f = 256 * np.vdot(rho, rho).real - 1
        fs[i] = f
        gs.append((cut, 1024 * (rho @ M)))
    fmax = fs.max()
    w = np.exp(beta * (fs - fmax)); Z = w.sum(); w /= Z
    val = fmax + np.log(Z) / beta
    g = np.zeros(65536, complex)
    for wi, (cut, G) in zip(w, gs):
        g += wi * PROB.unflatten(G, cut).ravel()
    g -= np.vdot(s, g).real * s
    return val, g / nrm, np.sqrt(max(fmax, 0))


def release(psi, deadline, log, on_state, betas=(200., 800., 3000.)):
    x = np.r_[psi.real, psi.imag]
    for beta in betas:
        if time.time() > deadline:
            break

        def fun(z):
            ps = z[:65536] + 1j * z[65536:]
            v, g, _ = full_value_grad(ps, beta)
            return v, np.r_[g.real, g.imag]
        it = [0]

        def cb(z):
            it[0] += 1
            if it[0] % 10 == 0:
                ps = z[:65536] + 1j * z[65536:]
                on_state(ps)
            if time.time() > deadline:
                raise StopIteration
        try:
            res = minimize(fun, x, jac=True, method='L-BFGS-B', callback=cb, options=dict(maxiter=400, gtol=1e-12))
            x = res.x
        except StopIteration:
            pass
        ps = x[:65536] + 1j * x[65536:]
        e = on_state(ps)
        log(f"release beta={beta} -> max_err {e:.12f}")
    return x[:65536] + 1j * x[65536:]


# ---------- neighbours ----------
def neighbour(gens, rng, tries=200):
    n = len(gens)
    for _ in range(tries):
        i = int(rng.integers(n))
        rest = [g for j, g in enumerate(gens) if j != i]
        cb = centralizer(rest)
        coeff = rng.integers(0, 2, size=len(cb))
        a = b = 0
        for c, (x, y) in zip(coeff, cb):
            if c:
                a ^= x; b ^= y
        if not (a or b):
            continue
        if gf2_rank([sym_vec(x, y) for x, y, _ in rest] + [sym_vec(a, b)]) != n:
            continue
        if gf2_rank([sym_vec(x, y) for x, y, _ in gens] + [sym_vec(a, b)]) == n:
            continue  # h in old group: same code
        k = (pc(a & b) % 2) + 2 * int(rng.integers(2))
        new = rest[:i] + [(a, b, k)] + rest[i:]
        return new, i
    return None, None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--minutes', type=float, default=44.0)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--restarts0', type=int, default=400)
    ap.add_argument('--restarts', type=int, default=40)
    ap.add_argument('--smoke', action='store_true')
    args = ap.parse_args()
    t0 = time.time()
    deadline = t0 + 60 * args.minutes
    rng = np.random.default_rng(args.seed)
    tag = '_smoke' if args.smoke else ''
    logf = open(HERE / f'progress{tag}.log', 'a', buffering=1)
    codesf = open(HERE / f'codes{tag}.jsonl', 'a', buffering=1)

    def log(msg):
        logf.write(f"[{time.time() - t0:8.1f}s] {msg}\n")

    best = {'err': np.inf}

    def save_if_better(psi, src):
        psi = psi.reshape(SHAPE) / np.linalg.norm(psi)
        e = PROB.metrics(psi)['max_err']
        if e < best['err'] - 1e-13:
            best['err'] = e; best['src'] = src
            tmp = HERE / f'best_state{tag}.tmp.npy'
            np.save(tmp, psi)
            os.replace(tmp, HERE / f'best_state{tag}.npy')
            log(f"SAVED best_state max_err={e:.16f} from {src}")
        return e

    warm = np.load(ROOT / 'evo' / 'best_state.npy')
    save_if_better(warm, 'evo/best_state.npy')
    shared = ROOT / 'teams' / '427f0a7b-93f0-48e3-accb-b5caec2fdcb9' / 'shared_best.npy'
    if shared.exists():
        save_if_better(np.load(shared), 'shared_best.npy')
    log(f"incumbent {best['err']:.16f}; target c={C_STAR:.16f}")

    released = []

    def evaluate(gens, restarts, x0s=()):
        E, r = code_basis(gens, rng)
        if r != 8:
            return None
        R, W = cut_operators(gens, E)
        e, v, vals = logical_minimax(R, W, rng, restarts, x0s)
        psi = E @ v if v is not None else None
        return dict(err=e, psi=psi, vals=vals, nops=len(R), E=E, R=R, W=W, v=v)

    # Phase 1: psi*'s own code, whole logical space.
    msw = min_stab_weight(GENS0)
    r0 = evaluate(GENS0, args.restarts0 if not args.smoke else 30)
    # consistency check against engine metric at the optimum
    eng = PROB.metrics(r0['psi'].reshape(SHAPE))['max_err']
    hist = np.unique(np.round(r0['vals'], 6), return_counts=True)
    log(f"PHASE1 code0: min stab weight {msw}, {r0['nops']} logical ops, logical minimax {r0['err']:.16f} "
        f"(engine {eng:.16f}); endpoint histogram {list(zip(hist[0].tolist(), hist[1].tolist()))[:20]}")
    codesf.write(json.dumps(dict(step=0, gens=GENS0, err=r0['err'], engine=eng, phase=1)) + '\n')
    save_if_better(r0['psi'], 'code0 logical optimum')
    if r0['err'] < C_STAR - 1e-7:
        log("PHASE1 FOUND logical point below c in code0 -> release")
        release(r0['psi'], min(deadline, time.time() + 600), log, lambda p: save_if_better(p, 'release code0'))

    # Phase 2: random walk over neighbouring codes.
    cur, cur_err, cur_v = GENS0, r0['err'], r0['v']
    step = 0; n_eval = 0; n_fatal = 0; below = 0
    best_code = (cur_err, cur)
    temp = 0.02
    runner_up = dict(err=np.inf, psi=None, step=None)
    while time.time() < deadline - (60 if not args.smoke else 0):
        step += 1
        new, i = neighbour(cur, rng)
        if new is not None and rng.random() < 0.3:
            new2, i2 = neighbour(new, rng)
            if new2 is not None:
                new, i = new2, (i, i2)
        if new is None:
            continue
        if not released and not args.smoke and time.time() > deadline - 600 and runner_up['psi'] is not None:
            released.append('runner-up')
            log(f"late release of best non-c code state (logical {runner_up['err']:.12f}, step {runner_up['step']})")
            release(runner_up['psi'], deadline - 30, log, lambda p: save_if_better(p, 'release runner-up'))
            continue
        w = min_stab_weight(new)
        if w <= 4:
            n_fatal += 1  # some cut contains a stabilizer element: that cut error >= 1
            if step % 200 == 0:
                log(f"step {step}: evaluated {n_eval}, fatal {n_fatal}, cur {cur_err:.10f}, best code {best_code[0]:.10f}")
            continue
        r = evaluate(new, args.restarts)
        if r is None:
            continue
        n_eval += 1
        rec = dict(step=step, replaced=i, gens=new, err=r['err'], minw=w, nops=r['nops'])
        codesf.write(json.dumps(rec) + '\n')
        if C_STAR + 1e-6 < r['err'] < runner_up['err']:
            runner_up.update(err=r['err'], psi=r['psi'], step=step)
        if r['err'] < best_code[0] - 1e-10:
            best_code = (r['err'], new)
            log(f"new best code err {r['err']:.14f} at step {step} (min stab weight {w})")
        if r['err'] < C_STAR - 1e-7:
            below += 1
            eng = save_if_better(r['psi'], f'code step {step} logical')
            log(f"BELOW c: code at step {step} logical minimax {r['err']:.14f} engine {eng:.14f}; gens {new}")
            if len(released) < 6:
                released.append(step)
                release(r['psi'], min(deadline, time.time() + 420), log,
                        lambda p, s=step: save_if_better(p, f'release step {s}'))
        accept = r['err'] <= cur_err or rng.random() < np.exp(-(r['err'] - cur_err) / temp)
        if accept:
            cur, cur_err = new, r['err']
        if r['err'] > 0.9 and rng.random() < 0.5:
            cur, cur_err = best_code[1], best_code[0]  # restart from best when lost
        if n_eval % 10 == 0:
            log(f"step {step}: evaluated {n_eval}, fatal {n_fatal}, below c {below}, cur {cur_err:.10f}, "
                f"best code {best_code[0]:.12f}, best state {best['err']:.14f}")
        if args.smoke and n_eval >= 3:
            break
    summ = dict(best_state_err=best['err'], best_src=best.get('src'), code0_logical=r0['err'],
                best_code_err=best_code[0], best_code=best_code[1], evaluated=n_eval, fatal=n_fatal,
                below_c=below, seconds=time.time() - t0)
    with open(HERE / f'summary{tag}.json', 'w') as fh:
        json.dump(summ, fh, indent=1)
    log(f"DONE {summ}")


if __name__ == '__main__':
    main()
