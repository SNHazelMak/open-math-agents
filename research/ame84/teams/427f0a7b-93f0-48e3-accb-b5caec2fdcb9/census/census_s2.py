"""Blind graph-orbit sector starts and support-enumerator audit. Run from ame84."""
import ast
import csv
import itertools
import json
import math
import os
import sys
import time
import traceback
from collections import Counter
from fractions import Fraction

import numpy as np
import census as c

HERE = c.HERE
RNG = np.random.default_rng(427002)
BIT = ((c.WORDS[None, :] >> np.arange(15, -1, -1)[:, None]) & 1).astype('B')
FULL = [(cut, 1) for cut in c.P.cuts]


def audit():
    # Read constants only: the published frame reconstruction loads a disallowed checkpoint.
    model = c.ROOT/'notes'/'aletheia'/'36426e0b-0034-4477-afa5-8711502fdc9b'/'model.py'
    gens = next(ast.literal_eval(n.value) for n in ast.parse(model.read_text()).body
                if isinstance(n, ast.Assign) and getattr(n.targets[0], 'id', '') == 'GENS')
    group = [0]
    for a, b, _ in gens:
        group += [v ^ ((a << 16) | b) for v in group]
    assert len(set(group)) == 8192
    counts = Counter()
    for v in group:
        u = (v | v >> 16) & 65535
        counts[sum(1 << i for i in range(8) if u & (3 << (14-2*i)))] += 1
    sizes = Counter()
    for pi in itertools.permutations(range(8)):
        if not all(counts[sum(1 << pi[i] for i in range(8) if m >> i & 1)] == n
                   for m, n in counts.items()):
            continue
        remaining, lengths = set(range(8)), []
        while remaining:
            i = next(iter(remaining))
            n = 0
            while i in remaining:
                remaining.remove(i)
                n += 1
                i = pi[i]
            lengths.append(n)
        sizes[str(tuple(sorted(lengths, reverse=True)))] += 1
    return dict(support_automorphisms=sizes, weight_le4=sum(
        n for m, n in counts.items() if 0 < m.bit_count() <= 4))


def edge_orbits(layout):
    p = np.repeat(2 * layout.pi, 2) + np.tile([0, 1], 8)
    remaining = {(i, j) for i in range(16) for j in range(i+1, 16) if i//2 != j//2}
    out = []
    while remaining:
        edge = min(remaining)
        orbit = []
        while edge in remaining:
            remaining.remove(edge)
            orbit.append(edge)
            edge = tuple(sorted(p[list(edge)]))
        out.append(orbit)
    return out


def graph_pool(layout, n, k):
    # Batched exact GF(2) Gaussian elimination. Rank only prioritizes seed graphs;
    # neither these ranks nor the ranking statistic score a candidate wavefunction.
    orbits = edge_orbits(layout)
    bits = RNG.integers(2, size=(n, len(orbits)), dtype='B')
    matrices = np.zeros((n, 16, 16), dtype='B')
    for j, orbit in enumerate(orbits):
        for u, v in orbit:
            matrices[:, u, v] = matrices[:, v, u] = bits[:, j]
    cost = np.zeros(n, dtype=int)
    for (a, b), mult in layout.cuts:
        u, v = [np.repeat(2*np.array(z), 2)+np.tile([0, 1], 4) for z in (a, b)]
        mat = matrices[:, u[:, None], v]
        rows = np.packbits(mat, axis=2)[:, :, 0].copy()
        rank = np.zeros(n, dtype=int)
        for mask in (128, 64, 32, 16, 8, 4, 2, 1):
            eligible = rows & mask != 0
            piv = eligible.argmax(axis=1)
            q = rows[np.arange(n), piv].copy()
            rank += eligible.any(axis=1)
            rows ^= eligible * q[:, None]
        cost += mult * ((1 << (8-rank)) - 1)
    idx = np.argsort(cost, kind='stable')
    selected, seen = [], set()
    for i in idx:
        key = bits[i].tobytes()
        if key in seen:
            continue
        seen.add(key)
        phase = np.zeros(65536, dtype='B')
        for u, v in zip(*np.where(np.triu(matrices[i], 1))):
            phase ^= BIT[u] & BIT[v]
        selected.append((phase, int(cost[i])))
        if len(selected) == k:
            break
    return selected


def seed(b, phase, restart):
    # The invariant chirp commutes with T. Attach non-invariant random graph-basis
    # characters before projection: a bare invariant chirp can miss a character.
    z = np.zeros(b.dim, dtype='F')
    for _ in range((2, 6, 12)[restart]):
        mask = RNG.integers(1, 2**16)
        char = np.bitwise_xor.reduce(BIT[((mask >> np.arange(16)) & 1).astype(bool)], axis=0)
        wave = (1.-2.*(phase ^ char)).astype('F') / 256
        z += (RNG.normal()+1j*RNG.normal()) * b.adj(wave)
    kick = c.normalize((RNG.normal(size=b.dim)+1j*RNG.normal(size=b.dim)).astype('F'))
    return c.normalize(c.normalize(z)+.028*kick) if np.linalg.norm(z) > 1e-5 else kick


def sector_list():
    by_type = {t: {} for t in c.TYPES}
    with (HERE/'sectors.tsv').open() as f:
        for row in csv.DictReader(f, delimiter='\t'):
            if int(row['rank_cap']) < 256:
                continue
            t = ast.literal_eval(row['cycles'])
            key = row['canonical_twists'], Fraction(row['canonical_mu_turns'])
            by_type[t][key] = int(row['dimension'])
    # First compare twisted and plain characters across the seven geometries.
    pools = []
    for t, batch in by_type.items():
        items = list(batch)
        RNG.shuffle(items)
        items.sort(key=lambda x: (x[1] != 0, 'Q' in x[0], 'A' not in x[0]))
        pools.append([(t, *key, batch[key]) for key in items])
    return [s for group in itertools.zip_longest(*pools) for s in group if s]


def power_screen():
    # A pure diagonal power acts by a local phase at every site. A balanced
    # nontrivial local factor has trace zero, so a supported <=4-site product
    # cannot stabilize an AME. Every nontrivial factor here has eigenspaces <=2.
    seen, veto = set(), Counter()
    with (HERE/'sectors.tsv').open() as f:
        for r in csv.DictReader(f, delimiter='\t'):
            t = ast.literal_eval(r['cycles'])
            lab = r['canonical_twists']
            key = t, lab, r['canonical_mu_turns']
            if key in seen:
                continue
            seen.add(key)
            for k in (1, 2, 3):
                order = math.lcm(*t)
                w = sum(n for n, l in zip(t, lab) if
                        any(k*(order//n)*v % 4 for v in c.DIAG[l]))
                if 0 < w <= 4:
                    veto[int(r['rank_cap'])] += 1
                    break
    return dict(veto)


def log(name, data):
    with (HERE/name).open('a') as f:
        print(json.dumps(data), file=f)


def run(smoke, pilot=False):
    start = time.monotonic()
    name = 'smoke_s2' if smoke else 'pilot_s2' if pilot else 'census_s2'
    summary = audit()
    log(name+'.jsonl', dict(stage='support_audit', **summary, power_veto_by_s1_cap=power_screen()))
    sectors = sector_list()
    assert len(sectors) == 123
    layouts, pools = {}, {}
    record = c.Record(smoke or pilot)
    shared = HERE.parent/'shared_best.npy'
    if shared.exists() and not smoke:
        record(np.load(shared, allow_pickle=False))
    cols = ('cycles', 'twists', 'mu_turns', 'dimension', 'restart', 'stage',
            'graph_rank_cost', 'max_err', 'release_drop', 'nonmax_triples')
    def row(data):
        path = HERE/(name+'.tsv')
        fresh = not path.exists()
        with path.open('a', newline='') as f:
            wr = csv.DictWriter(f, fieldnames=cols, delimiter='\t')
            if fresh:
                wr.writeheader()
            wr.writerow(data)
    low = math.inf
    for t, lab, mu, dim in sectors:
        if time.monotonic()-start > 2590:
            break
        if t not in layouts:
            layouts[t] = c.Layout(t)
            pools[t] = graph_pool(layouts[t], 32 if smoke else 4096, 6)
        L = layouts[t]
        j = int(mu * L.order)
        b = c.Basis(L, L.phases(lab), j)
        assert b.dim == dim
        blocks = L.charge_blocks(lab, j)
        meta = dict(cycles=str(t), twists=lab, mu_turns=str(mu), dimension=dim)
        best = math.inf
        for r in range(3):
            phase, cost = pools[t][int(RNG.integers(len(pools[t])))]
            z = seed(b, phase, r)
            initial = record(b.expand(z))
            log(name+'.jsonl', dict(**meta, restart=r, initial=initial, graph_rank_cost=cost))
            s = c.descend(z, b, L.cuts, 3 if smoke else 108, record, blocks)
            v = record(s)
            if initial < v:
                s, v = b.expand(z), initial
            row(dict(**meta, restart=r, stage='restricted', graph_rank_cost=cost,
                     max_err=v, nonmax_triples=json.dumps(c.triple_fingerprint(s))))
            if v < best:
                champ, best, win, win_cost = s, v, r, cost
        release = c.normalize(champ.ravel()+.018*c.normalize(c.random_z(65536)))
        s = c.descend(release, None, FULL, 3 if smoke else 72, record)
        rv = record(s)
        row(dict(**meta, restart=win, stage='release', graph_rank_cost=win_cost,
                 max_err=rv, release_drop=best-rv,
                 nonmax_triples=json.dumps(c.triple_fingerprint(s))))
        log(name+'.jsonl', dict(**meta, restricted=best, released=rv, drop=best-rv,
                                seconds=time.monotonic()-start))
        if not (smoke or pilot) and min(best, rv) < low:
            low = min(best, rv)
            with (HERE/'notebook.md').open('a') as f:
                print(f"\n- **Numerical (S2 running best)**: {meta}; restricted {best:.12g}, "
                      f"released {rv:.12g}, drop {best-rv:.8g}. Reproduce with the S2 job command.", file=f)
        if smoke or pilot:
            break


if __name__ == '__main__':
    with (HERE/'s2_errors.log').open('a', buffering=1) as err:
        sys.stderr = err
        try:
            run('--smoke' in sys.argv, '--pilot' in sys.argv)
        except Exception:
            traceback.print_exc(file=err)
            sys.exit(1)
