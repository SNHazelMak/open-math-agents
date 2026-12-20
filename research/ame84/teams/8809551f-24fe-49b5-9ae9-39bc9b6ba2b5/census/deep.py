"""Deeper search in the top-15 unexcluded twisted sectors. Run from research/ame84.

Phase 1: rank the 123 unexcluded representatives by dimension and by the weight of the
record state (relabelled by each of its Moebius-Kantor automorphisms of matching cycle type,
then local-unitary fitted by monotone polar ascent) inside the sector.
Phase 2: per sector, diverse starts (record-symmetrised, record+noise, Haar, graph/code),
restricted descent, release of the best endpoints to the full space.
"""
import ast
import csv
import itertools as it
import json
import math
import os
import sys
import time
import traceback
from fractions import Fraction

import numpy as np

import census as c
import census_s2 as g2

HERE = c.HERE
P = c.P
RNG = np.random.default_rng(880955)
FULL = [(cut, 1) for cut in P.cuts]
ARGS = sys.argv[1:]
SMOKE = '--smoke' in ARGS
DEADLINE = 150 if SMOKE else 2580
T0 = time.monotonic()
PRE = 'smoke_' if SMOKE else ''


def now():
    return time.monotonic() - T0


def log(msg):
    with (HERE/(PRE+'progress.log')).open('a') as f:
        print(f'[{now():7.1f}s] {msg}', file=f)


def jlog(row):
    with (HERE/(PRE+'endpoints.jsonl')).open('a') as f:
        print(json.dumps(row), file=f)


def atomic_json(name, obj):
    tmp = HERE/(name+'.part')
    tmp.write_text(json.dumps(obj, indent=1))
    os.replace(tmp, HERE/name)


def cycle_type(p):
    seen, out = set(), []
    for i in range(8):
        if i in seen:
            continue
        n, j = 0, i
        while j not in seen:
            seen.add(j)
            j = p[j]
            n += 1
        out.append(n)
    return tuple(sorted(out, reverse=True))


def mk_automorphisms(state):
    tri = frozenset(c.triple_fingerprint(state))
    trips = [tuple(int(ch) for ch in t) for t in tri]
    auts = []
    for p in it.permutations(range(8)):
        if all(''.join(map(str, sorted(p[x] for x in t))) in tri for t in trips):
            auts.append(p)
    return sorted(tri), auts


def relabel_for(p, lengths):
    """sigma with sigma p sigma^-1 = layout pi (consecutive cycles), cycles matched by length."""
    cycles, seen = [], set()
    for i in range(8):
        if i in seen:
            continue
        cyc, j = [], i
        while j not in seen:
            seen.add(j)
            cyc.append(j)
            j = p[j]
        cycles.append(cyc)
    cycles.sort(key=len, reverse=True)
    sigma = np.zeros(8, int)
    start = 0
    for n, cyc in zip(lengths, cycles):
        assert len(cyc) == n
        for k, x in enumerate(cyc):
            sigma[x] = start + k
        start += n
    return sigma


def apply_lu(x, us, skip=None):
    for i, u in enumerate(us):
        if i != skip:
            x = np.moveaxis(np.tensordot(u, x, axes=(1, i)), 0, i)
    return x


def polar(m):
    w, _, vh = np.linalg.svd(m)
    return w @ vh


def lu_fit(psi, b, sweeps, init=None):
    """Monotone ascent of ||P_V (U psi)||^2 over product unitaries U (convex in each U_i)."""
    us = [np.eye(4, dtype=complex) for _ in range(8)] if init is None else list(init)
    f = 0.
    for _ in range(sweeps):
        for i in range(8):
            phi = apply_lu(psi, us, skip=i)
            x = np.moveaxis(np.tensordot(us[i], phi, axes=(1, i)), 0, i)
            y = b.expand(b.adj(x.astype('F'))).astype(complex)
            others = [k for k in range(8) if k != i]
            gmat = np.tensordot(y, phi.conj(), axes=(others, others))
            us[i] = polar(gmat)
        x = apply_lu(psi, us)
        z = b.adj(x.astype('F'))
        f = float(np.vdot(z, z).real)
    return f, z, us


def haar_u(rng):
    q, r = np.linalg.qr(rng.normal(size=(4, 4))+1j*rng.normal(size=(4, 4)))
    return q * (np.diag(r)/abs(np.diag(r)))


def is_mk(trips):
    if len(trips) != 8:
        return False
    deg = np.zeros(8, int)
    pairs = set()
    for t in trips:
        for ch in t:
            deg[int(ch)] += 1
        for a, bb in it.combinations(t, 2):
            if (a, bb) in pairs:
                return False
            pairs.add((a, bb))
    return bool(np.all(deg == 3))


def fingerprint(s):
    s = c.normalize(s.astype(complex)).reshape(P.shape)
    e = P.cut_errors(s)
    fp = c.triple_fingerprint(s)
    return dict(max_err=float(e.max()), min_err=float(e.min()),
                n_active=int(np.sum(e > e.max()-1e-4)), n_nonmax_triples=len(fp),
                mk=is_mk(list(fp)), triple_defects=sorted(round(v, 5) for v in fp.values()),
                nonmax_triples=sorted(fp))


def load_sectors():
    seen = {}
    with (HERE/'sectors.tsv').open() as f:
        for row in csv.DictReader(f, delimiter='\t'):
            if int(row['rank_cap']) < 256:
                continue
            t = ast.literal_eval(row['cycles'])
            key = (t, row['canonical_twists'], Fraction(row['canonical_mu_turns']))
            seen[key] = int(row['dimension'])
    assert len(seen) == 123, len(seen)
    return seen


class Rec(c.Record):
    # Save only real improvements (not roundoff re-descents onto the incumbent's value).
    def __call__(self, s):
        v = c.score(s)
        if v < self.threshold - 1e-9:
            self.threshold = v
            self.save(s)
            log(f'NEW BEST {v!r} saved')
        return v


def main():
    log(f'start smoke={SMOKE}')
    record = Rec(SMOKE)
    inc = np.load(c.ROOT/'evo'/'best_state.npy', allow_pickle=False).astype(complex)
    inc = inc/np.linalg.norm(inc)
    shared = HERE.parent/'shared_best.npy'
    if shared.exists():
        sh = np.load(shared, allow_pickle=False)
        v = record(sh)
        log(f'shared_best loaded, score {v}')
    log(f'incumbent {record.threshold}')
    tri, auts = mk_automorphisms(inc)
    log(f'record nonmax triples {tri}; MK automorphisms {len(auts)}')
    by_type = {}
    for p in auts:
        by_type.setdefault(cycle_type(p), []).append(p)
    log('automorphism cycle types ' + json.dumps({str(k): len(v) for k, v in by_type.items()}))
    sectors = load_sectors()
    layouts = {}

    # ---------------- Phase 1: structural similarity ----------------
    sim = {}
    p1_end = 25 if SMOKE else 480
    keys = sorted(sectors, key=lambda k: (k[0] != (4, 4), -sectors[k]))
    if SMOKE:
        keys = [((4, 4), 'AA', Fraction(1, 4))] + [k for k in keys if k[0] == (4, 4)][:1]
    for key in keys:
        t, lab, mu = key
        if t not in layouts:
            layouts[t] = c.Layout(t)
        L = layouts[t]
        b = c.Basis(L, L.phases(lab), int(mu*L.order))
        cands = []
        perms = by_type.get(t, [])
        if not perms:  # type not in the record's MK group: arbitrary relabelling as a control
            perms = [tuple(np.argsort(RNG.permutation(8)))]
        for p in perms:
            sigma = relabel_for(p, t)
            for axes in (np.argsort(sigma), sigma):
                for cj in (0, 1):
                    x = (inc.conj() if cj else inc).transpose(axes)
                    z = b.adj(x.astype('F'))
                    cands.append((float(np.vdot(z, z).real), cj, tuple(int(a) for a in axes)))
        cands.sort(reverse=True)
        best = (cands[0][0], None, cands[0][2], cands[0][1])
        if now() < p1_end and best[0] < 0.999:
            for w0, cj, axes in cands[:2]:
                f, z, us = lu_fit((inc.conj() if cj else inc).transpose(axes), b, 6 if SMOKE else 10)
                if f > best[0]:
                    best = (f, us, axes, cj)
        sim[key] = best
        jlog(dict(phase='similarity', cycles=str(t), twists=lab, mu_turns=str(mu), dim=sectors[key],
                  raw_weight=cands[0][0], lu_weight=best[0], fitted=best[1] is not None, conj=best[3], seconds=now()))
    log('phase1 done')

    rec_key = ((4, 4), 'AA', Fraction(1, 4))
    dims = {k: sectors[k] for k in sim}
    rank_w = {k: r for r, k in enumerate(sorted(sim, key=lambda k: -sim[k][0]))}
    rank_d = {k: r for r, k in enumerate(sorted(sim, key=lambda k: -dims[k]))}
    order = sorted(sim, key=lambda k: (rank_w[k]+0.5*rank_d[k], -sim[k][0]))
    top = ([rec_key] if rec_key in sim else []) + [k for k in order if k != rec_key]
    top = top[:3 if SMOKE else 15]
    atomic_json(PRE+'ranking.json', [dict(cycles=str(k[0]), twists=k[1], mu_turns=str(k[2]), dim=dims[k],
                                          lu_weight=sim[k][0], rank_weight=rank_w[k], rank_dim=rank_d[k],
                                          selected=k in top) for k in order])
    log('top: ' + '; '.join(f'{k[0]} {k[1]} {k[2]} d={dims[k]} w={sim[k][0]:.4f}' for k in top))

    # ---------------- Phase 2: deep multi-start ----------------
    floors = {}
    pools = {}
    steps = 3 if SMOKE else 220
    rel_steps = 3 if SMOKE else 70
    for si, key in enumerate(top):
        remaining = DEADLINE - now()
        if remaining < 20:
            break
        budget = remaining/(len(top)-si)
        s_start = now()
        t, lab, mu = key
        L = layouts[t]
        j = int(mu*L.order)
        b = c.Basis(L, L.phases(lab), j)
        blocks = L.charge_blocks(lab, j)
        if t not in pools:
            pools[t] = g2.graph_pool(L, 32 if SMOKE else 2048, 8)
        w, us, axes, cj = sim[key]
        src = inc.conj() if cj else inc
        xr = src.transpose(axes)
        if us is not None:
            xr = apply_lu(xr, us)
        zrec = c.normalize(b.adj(xr.astype('F')))
        meta = dict(cycles=str(t), twists=lab, mu_turns=str(mu), dim=dims[key], lu_weight=w)
        kinds = ['record', 'random', 'code', 'record_noise0.3', 'random', 'code', 'record_lu_rand',
                 'record_noise1.0', 'random', 'code']
        ends = []
        k = 0
        step_cost = None
        while True:
            kind = kinds[k % len(kinds)] if k < len(kinds) else ['random', 'code', 'record_noise1.0'][k % 3]
            est = (step_cost or 0.06)*(steps + 2*rel_steps*1.5)
            if k >= (1 if SMOKE else 3) and now()-s_start + est > budget:
                break
            if SMOKE and k >= 3:
                break
            if kind == 'record':
                z = zrec
            elif kind.startswith('record_noise'):
                eps = float(kind[12:])
                z = c.normalize(zrec + eps*c.normalize(c.random_z(b.dim)))
            elif kind == 'record_lu_rand':
                f, z, _ = lu_fit(src.transpose(axes), b, 4, init=[haar_u(RNG) for _ in range(8)])
                z = c.normalize(z)
            elif kind == 'random':
                z = c.normalize(c.random_z(b.dim))
            else:
                phase, _ = pools[t][int(RNG.integers(len(pools[t])))]
                z = g2.seed(b, phase, int(RNG.integers(3)))
            init = record(b.expand(z))
            t1 = now()
            s = c.descend(z, b, L.cuts, steps, record, blocks)
            step_cost = (now()-t1)/steps
            v = record(s)
            fp = fingerprint(s)
            ends.append((v, kind, s))
            jlog(dict(phase='restricted', **meta, start=k, kind=kind, initial=init, floor=v,
                      steps=steps, seconds=now(), **fp))
            log(f'{t} {lab} {mu} start {k} {kind}: init {init:.4f} -> {v:.6f} (mk={fp["mk"]}, '
                f'nonmax={fp["n_nonmax_triples"]})')
            k += 1
        ends.sort(key=lambda e: e[0])
        rel = [ends[0]] + [e for e in ends[1:] if e[1] != ends[0][1]][:1]
        rel_best = math.inf
        for v, kind, s in rel:
            seed = c.normalize(s.ravel() + 0.012*c.normalize(c.random_z(65536)))
            s2 = c.descend(seed, None, FULL, rel_steps, record)
            rv = record(s2)
            rel_best = min(rel_best, rv)
            fp = fingerprint(s2)
            jlog(dict(phase='released', **meta, kind=kind, restricted=v, floor=rv, drop=v-rv,
                      seconds=now(), **fp))
            log(f'  release {kind}: {v:.6f} -> {rv:.6f}')
        by_kind = {}
        for v, kind, _ in ends:
            kk = kind.split('_')[0]
            by_kind[kk] = min(by_kind.get(kk, math.inf), v)
        floors[f'{t} {lab} {mu}'] = dict(dim=dims[key], lu_weight=w, starts=len(ends),
                                         restricted_floor=ends[0][0], restricted_by_kind=by_kind,
                                         released_floor=rel_best, all_restricted=sorted(e[0] for e in ends))
        atomic_json(PRE+'floors.json', dict(incumbent_or_better=record.threshold, sectors=floors))
    log(f'done; best saved value {record.threshold}')


if __name__ == '__main__':
    with (HERE/(PRE+'errors.log')).open('a', buffering=1) as err:
        sys.stderr = err
        try:
            main()
        except Exception:
            traceback.print_exc(file=err)
            sys.exit(1)
