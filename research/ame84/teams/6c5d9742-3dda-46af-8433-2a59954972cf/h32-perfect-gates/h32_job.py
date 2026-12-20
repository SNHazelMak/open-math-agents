"""H32 job: six perfect F4 gates around the 34/35-flat Clifford seed; optimise interlayer U(4)s and gate phases,
then release the best endpoints to the full 4^8 space. Logs to log.txt, saves best_state.npy (normalised)."""
import os, sys, time, json, argparse
import numpy as np
from scipy.optimize import minimize
from scipy.linalg import expm, expm_frechet, polar

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, HERE)
sys.path.insert(0, ROOT)
from h32lib import Circuit, choi, cut_errs_grad, lse_errs_grad, cut_list, kron4, is_2unitary, gate_matrix  # noqa: E402
from engine.core import Problem  # noqa: E402

ap = argparse.ArgumentParser()
ap.add_argument('--budget', type=float, default=2580.0)  # seconds; job is killed at 2700
ap.add_argument('--family-frac', type=float, default=0.62)
ap.add_argument('--seed', type=int, default=32)
ap.add_argument('--tag', default='')
ap.add_argument('--iters', type=int, default=80)
ap.add_argument('--rel-iters', type=int, default=150)
args = ap.parse_args()
T0 = time.time()
RECORD = 2 * np.sqrt(3) - 3
LOG = os.path.join(HERE, 'log%s.txt' % args.tag)
OUT = os.path.join(HERE, 'best_state%s.npy' % args.tag)
RES = os.path.join(HERE, 'results%s.json' % args.tag)
PROB = Problem(8, 4)
rng = np.random.default_rng(args.seed)


def log(msg):
    with open(LOG, 'a', encoding='utf8') as f:
        f.write('[%7.1fs] %s\n' % (time.time() - T0, msg))


def elapsed():
    return time.time() - T0


best = {'err': np.inf}
endpoints = []


def consider(psi, label):
    psi = psi / np.linalg.norm(psi)
    m = PROB.metrics(psi)['max_err']
    if m < best['err']:
        best['err'] = m
        best['label'] = label
        tmp = OUT + '.tmp.npy'
        np.save(tmp, psi.astype(np.complex128))
        os.replace(tmp, OUT)
        log('NEW BEST %.12f (%s)%s' % (m, label, '  *** BELOW RECORD ***' if m < RECORD - 1e-12 else ''))
    return m


def fingerprint(psi):
    e = np.sqrt(np.maximum(cut_errs_grad(psi / np.linalg.norm(psi), need_grad=False)[0], 0))
    mx = e.max()
    return {'max_err': float(mx), 'n_active_1e-4': int(np.sum(e > mx - 1e-4)), 'n_flat_1e-8': int(np.sum(e < 1e-8)),
            'min_err': float(e.min()), 'mean_err': float(e.mean()),
            'sorted_top6': [round(float(x), 6) for x in np.sort(e)[::-1][:6]],
            'worst_cut': cut_list()[int(np.argmax(e))][0]}


def save_results():
    tmp = RES + '.tmp'
    with open(tmp, 'w', encoding='utf8') as f:
        json.dump({'best': {k: (float(v) if isinstance(v, (np.floating, float)) else v) for k, v in best.items()},
                   'record': RECORD, 'elapsed': elapsed(), 'endpoints': endpoints}, f, indent=1)
    os.replace(tmp, RES)


# ---------------- family parametrisation ----------------
C = Circuit()
HB = []
for a in range(4):
    for b in range(4):
        B = np.zeros((4, 4), complex)
        if a == b:
            B[a, a] = 1
        elif a < b:
            B[a, b] = B[b, a] = 1 / np.sqrt(2)
        else:
            B[a, b] = -1j / np.sqrt(2); B[b, a] = 1j / np.sqrt(2)
        HB.append(B)
HB = np.array(HB)
NW, NT = 8 * 16, 6 * 16


def unpack(x, base):
    h = x[:NW].reshape(8, 16)
    th = x[NW:].reshape(6, 16)
    Hs = [np.tensordot(h[k], HB, 1) for k in range(8)]
    Ws = [base[k] @ expm(1j * Hs[k]) for k in range(8)]
    return Hs, Ws, th


def forward(x, base):
    Hs, Ws, th = unpack(x, base)
    A = [C.layer(l, th) for l in range(3)]
    V1, V2 = kron4(Ws[:4]), kron4(Ws[4:])
    U = A[2] @ V2 @ A[1] @ V1 @ A[0]
    return U, (Hs, Ws, th, A, V1, V2)


def kron_grad(GV, Ws, w):
    T = GV.reshape((4,) * 8)
    others = [np.conj(Ws[k]) for k in range(4)]
    letters_o, letters_i = 'abcd', 'efgh'
    spec = letters_o + letters_i
    ops, sub = [T], [spec]
    for k in range(4):
        if k != w:
            ops.append(others[k]); sub.append(letters_o[k] + letters_i[k])
    return np.einsum(','.join(sub) + '->' + letters_o[w] + letters_i[w], *ops)


def backward(GU, cache, base):
    Hs, Ws, th, A, V1, V2 = cache
    # U = A2 V2 A1 V1 A0
    L2 = A[2]; R2 = A[1] @ V1 @ A[0]
    GV2 = L2.conj().T @ GU @ R2.conj().T
    L1 = A[2] @ V2; R1 = V1 @ A[0]
    GA1 = L1.conj().T @ GU @ R1.conj().T
    L0 = L1 @ A[1]; R0 = A[0]
    GV1 = L0.conj().T @ GU @ R0.conj().T
    GA0 = (L0 @ V1).conj().T @ GU
    GA2 = GU @ (V2 @ A[1] @ V1 @ A[0]).conj().T
    gh = np.zeros((8, 16))
    for blk, GV, off in ((Ws[:4], GV1, 0), (Ws[4:], GV2, 4)):
        for w in range(4):
            GW = kron_grad(GV, blk, w)
            k = off + w
            for a in range(16):
                dW = base[k] @ expm_frechet(1j * Hs[k], 1j * HB[a], compute_expm=False)
                gh[k, a] = 2 * np.real(np.vdot(GW, dW))
    gt = np.zeros((6, 16))
    for l, GA in enumerate((GA0, GA1, GA2)):
        P = C.P[2 * l] @ C.P[2 * l + 1]
        D = A[l].sum(axis=0)  # each column has exactly one nonzero = P_ij D_j
        s = np.sum(P * GA, axis=0)
        c = 2 * np.real(np.conj(s) * 1j * D)
        for k in (2 * l, 2 * l + 1):
            gt[k] += np.bincount(C.gidx[k], weights=c, minlength=16)
    return np.concatenate([gh.ravel(), gt.ravel()])


def psi_grad_to_U(gpsi):
    return gpsi.reshape(256, 256).T / 16.0


def lse_obj(x, base, tau):
    U, cache = forward(x, base)
    psi = choi(U)
    e, f, g = lse_errs_grad(psi, tau)
    return f, backward(psi_grad_to_U(g), cache, base)


def fam_state(x, base):
    return choi(forward(x, base)[0])


def rebase(x, base):
    _, Ws, th = unpack(x, base)
    return np.concatenate([np.zeros(NW), th.ravel()]), Ws


def family_opt(x, base, label, taus=(0.03, 0.006, 0.0015, 0.0004), iters=None, deadline=None):
    iters = iters or args.iters
    for tau in taus:
        if deadline and elapsed() > deadline:
            break
        r = minimize(lse_obj, x, args=(base, tau), jac=True, method='L-BFGS-B',
                     options={'maxiter': iters, 'gtol': 1e-10, 'ftol': 1e-14})
        x = r.x
        x, base = rebase(x, base)
        m = consider(fam_state(x, base), label + '/fam')
        log('  %s tau=%g nit=%d max_err=%.10f' % (label, tau, r.nit, m))
    return x, base


# ---------------- ambient release ----------------
def amb_obj(v, tau):
    psi = (v[:65536] + 1j * v[65536:]).reshape((4,) * 8)
    nrm = np.linalg.norm(psi); ph = psi / nrm
    e, f, g = lse_errs_grad(ph, tau)
    g = (g - np.real(np.vdot(ph, g)) * ph) / nrm
    g = 2 * g.ravel()  # real gradient = 2 * dF/dpsi^*
    return f, np.concatenate([g.real, g.imag])


def release(psi, label, taus=(0.003, 0.0008, 0.0002), iters=None, deadline=None):
    iters = iters or args.rel_iters
    v = np.concatenate([psi.ravel().real, psi.ravel().imag])
    for tau in taus:
        if deadline and elapsed() > deadline:
            break
        r = minimize(amb_obj, v, args=(tau,), jac=True, method='L-BFGS-B',
                     options={'maxiter': iters, 'gtol': 1e-12, 'ftol': 1e-15})
        v = r.x
        p = (v[:65536] + 1j * v[65536:]).reshape((4,) * 8)
        m = consider(p, label + '/release')
        log('  release %s tau=%g nit=%d max_err=%.10f' % (label, tau, r.nit, m))
    p = (v[:65536] + 1j * v[65536:]).reshape((4,) * 8)
    return p / np.linalg.norm(p)


# ---------------- record-frame fit ----------------
def fit_obj(x, base, R):
    U, cache = forward(x, base)
    t = np.vdot(R, U)
    return -abs(t) ** 2 / 65536.0, backward(-t * R / 65536.0, cache, base)


def record_frame_start(psi, inputs, label):
    outputs = [j for j in range(8) if j not in inputs]
    M = psi.transpose(list(outputs) + list(inputs)).reshape(256, 256) * 16  # rows = outputs, cols = inputs
    R, _ = polar(M)
    x = np.concatenate([np.zeros(NW), np.zeros(NT)])
    base = list(C.cliffs)
    bestfit = None
    for trial in range(3):
        x0 = x.copy()
        if trial:
            x0 = x0 + rng.normal(scale=0.5, size=x0.size)
        r = minimize(fit_obj, x0, args=(base, R), jac=True, method='L-BFGS-B', options={'maxiter': 150})
        if bestfit is None or r.fun < bestfit[0]:
            bestfit = (r.fun, r.x)
    fid = -bestfit[0]
    log('record-frame %s inputs=%s polar-fit fidelity |tr(R^+U)|^2/65536=%.4f' % (label, inputs, fid))
    return bestfit[1], base, fid


# ---------------- main ----------------
def main():
    log('=== H32 job start, args=%s, record=%.12f' % (vars(args), RECORD))
    seedU = C.unitary(C.cliffs, [np.zeros(16)] * 6)
    se = np.sqrt(cut_errs_grad(choi(seedU), need_grad=False)[0])
    bad = [cut_list()[i][0] for i in range(35) if se[i] > 1e-10]
    log('VERIFY seed: flat cuts=%d bad=%s bad_err=%.6f (rank-16 value sqrt(15)=%.6f)' %
        (int(np.sum(se < 1e-10)), bad, se.max(), np.sqrt(15)))
    log('VERIFY 2-unitary with random phases: %s' %
        [is_2unitary(gate_matrix(p, rng.uniform(0, 2 * np.pi, 16))) for p in C.perms])
    fam_deadline = args.budget * args.family_frac

    # deterministic finite non-Clifford rotation screen
    screen = []
    srng = np.random.default_rng(1234)
    dirs = [srng.normal(size=NW) for _ in range(6)]
    badidx = [i for i in range(35) if se[i] > 1e-10][0]
    S, Sc = cut_list()[badidx]
    for di, d in enumerate(dirs):
        for t in (0.1, 0.25, 0.5, 0.8, 1.2):
            x = np.concatenate([t * d / np.linalg.norm(d) * np.sqrt(8), np.zeros(NT)])
            psi = fam_state(x, C.cliffs)
            sv = np.linalg.svd(psi.transpose(S + Sc).reshape(256, 256), compute_uv=False)
            m = PROB.metrics(psi)['max_err']
            screen.append((m, di, t, float(sv.min() * 16), int(np.sum(sv > 1e-10))))
    screen.sort()
    for s in screen[:8]:
        log('screen dir=%d t=%.2f max_err=%.6f badcut min_sv*16=%.4g rank=%d' % (s[1], s[2], s[0], s[3], s[4]))
    starts = []
    for s in screen[:3]:
        d = dirs[s[1]]
        starts.append(('screen_d%d_t%.2f' % (s[1], s[2]),
                       np.concatenate([s[2] * d / np.linalg.norm(d) * np.sqrt(8), np.zeros(NT)]), list(C.cliffs)))
    for sc in (0.05, 0.3):
        starts.append(('seed_pert%.2f' % sc, rng.normal(scale=sc, size=NW + NT), list(C.cliffs)))
    # record frames
    warm = [('record', os.path.join(ROOT, 'evo', 'best_state.npy'))]
    sb = os.path.join(ROOT, 'teams', '6c5d9742-3dda-46af-8433-2a59954972cf', 'shared_best.npy')
    if os.path.exists(sb):
        warm.append(('shared', sb))
    rec_starts = []
    for name, path in warm:
        psi = np.load(path).astype(complex).reshape((4,) * 8)
        psi /= np.linalg.norm(psi)
        log('warm %s max_err=%.12f' % (name, PROB.metrics(psi)['max_err']))
        e = np.sqrt(cut_errs_grad(psi, need_grad=False)[0])
        order = np.argsort(e)
        for j, ci in enumerate(order[:2]):
            S0 = cut_list()[ci][0]
            for k in range(2):
                inp = list(rng.permutation(S0)) if k else list(S0)
                if elapsed() > fam_deadline * 0.3:
                    break
                x, base, fid = record_frame_start(psi, inp, '%s_c%d_%d' % (name, j, k))
                rec_starts.append((fid, '%s_c%d_%d' % (name, j, k), x, base))
    rec_starts.sort(key=lambda t: -t[0])
    for fid, lab, x, base in rec_starts[:3]:
        starts.insert(len(starts) // 2, (lab, x, base))

    fam_results = []
    si = 0
    while elapsed() < fam_deadline:
        if si < len(starts):
            lab, x, base = starts[si]
        else:
            sc = [0.6, 1.5, 3.0][si % 3]
            lab = 'rand%d_s%.1f' % (si, sc)
            x = np.concatenate([rng.normal(scale=sc, size=NW), rng.uniform(0, 2 * np.pi, NT)])
            base = list(C.cliffs)
        si += 1
        log('start %s' % lab)
        try:
            x, base = family_opt(x, base, lab, deadline=fam_deadline + 120)
        except Exception as ex:  # keep the job alive
            log('ERROR %s: %r' % (lab, ex))
            continue
        psi = fam_state(x, base)
        fp = fingerprint(psi)
        fp.update({'label': lab, 'stage': 'family', 'phase_spread': float(np.std(x[NW:]))})
        endpoints.append(fp)
        fam_results.append((fp['max_err'], lab, psi))
        log('ENDPOINT family %s %s' % (lab, json.dumps(fp)))
        save_results()
    fam_results.sort(key=lambda t: t[0])
    errs = [r[0] for r in fam_results]
    log('FAMILY FLOOR %.10f over %d starts; below record: %d; within 1e-3 of floor: %d; sorted=%s' %
        (errs[0] if errs else np.nan, len(errs), sum(e < RECORD - 1e-6 for e in errs),
         sum(e < errs[0] + 1e-3 for e in errs) if errs else 0, [round(e, 5) for e in errs]))
    save_results()

    # release best distinct endpoints to the full space
    seen = []
    for m, lab, psi in fam_results:
        if elapsed() > args.budget - 60:
            break
        if any(abs(m - s) < 1e-6 for s in seen):
            continue
        seen.append(m)
        if len(seen) > 4:
            break
        log('release start from %s (family %.8f)' % (lab, m))
        p = release(psi, lab, deadline=args.budget - 30)
        fp = fingerprint(p)
        fp.update({'label': lab, 'stage': 'release', 'family_err': m})
        endpoints.append(fp)
        log('ENDPOINT release %s %s' % (lab, json.dumps(fp)))
        save_results()
    # independent rescore of saved file
    if os.path.exists(OUT):
        s = np.load(OUT)
        log('RESCORE saved best: shape=%s norm=%.15f Problem(8,4).max_err=%.12f (record %.12f)' %
            (s.shape, np.linalg.norm(s), Problem(8, 4).metrics(s)['max_err'], RECORD))
    save_results()
    log('=== done')


if __name__ == '__main__':
    main()
