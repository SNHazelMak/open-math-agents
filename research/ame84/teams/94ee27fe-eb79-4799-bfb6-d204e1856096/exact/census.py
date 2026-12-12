"""Rooted frame DFS, followed by exact unrooted isomorphism reduction."""
import itertools as it
import json
import os
from pathlib import Path
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '4'
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
import numpy as np
from engine.core import Problem
from strategies import r6s2 as r


def store(name, obj):
    p = HERE / name
    tmp = p.with_suffix('.partial')
    tmp.write_text(json.dumps(obj, separators=(',', ':')), encoding='utf8')
    tmp.replace(p)


def warm():
    p = Problem(8, 4)
    dest = HERE / 'best_state.npy'
    base = p.metrics(np.load(dest))['max_err'] if dest.exists() else float('inf')
    for path in [ROOT / 'evo' / 'best_state.npy', HERE.parent / 'shared_best.npy']:
        if not path.exists():
            continue
        x = np.load(path).reshape((4,) * 8)
        if abs(np.linalg.norm(x) - 1) > 2e-15:
            x = x / np.linalg.norm(x)
        score = p.metrics(x)['max_err']
        if score < base:
            np.save(dest, x)
            base = score
    print('best =', p.metrics(np.load(dest))['max_err'], flush=True)


class Census:
    def __init__(self):
        self.cs = c = r.CodeStream(8, 4, 2, 2)
        self.g = g = c.geo
        self.n = n = c.n_sub
        self.order = c.order
        self.rank = np.argsort(self.order)
        self.w, self.keys, self.so = r._sub_keys(g)
        per = []
        for perm in it.permutations(range(3)):
            ix = [2*i+j for i in perm for j in (0, 1)]
            for h in r._block_diag_gl(2, 2, 3):
                mapped = g.perm_of(h[ix])
                ids = self.img(mapped, g.E[c.order])
                per.append(self.rank[ids])
        self.per = np.array(per, dtype=np.int16)
        self.base = sum(1 << i for i in range(n))
        self.hyp = [tuple(int(h) for h in hs) for hs in c.hyps_of]
        self.inh = [sum(1 << i for i, hs in enumerate(self.hyp) if h in hs) for h in range(63)]
        self.initial = list(map(int,c.counts0))
        for h, ct in enumerate(self.initial):
            if ct >= 3:
                self.base &= ~self.inh[h]
        self.weights = np.array([n**j for j in range(4,-1,-1)], dtype=np.int64)
        self.basic = np.array([tuple(i for i in range(1,64) if (i & a).bit_count()%2 == 0) for a in range(1,64)])

    def img(self, mp, el):
        return self.so[np.searchsorted(self.keys,np.sort(mp[el], axis=-1) @ self.w)]

    def advance(self, c, counts, allowed):
        nc = counts.copy()
        for h in self.hyp[c]:
            nc[h] += 1
            assert nc[h] <= 3
            if nc[h] == 3:
                allowed &= ~self.inh[h]
        return nc, allowed

    def rootmin(self, ranks):
        images = self.per[:, ranks]
        images.sort(axis=1)
        return int((images @ self.weights).min())

    def decode(self, code):
        v = []
        for _ in range(5):
            code, j = divmod(code,self.n)
            v.append(j)
        return list(self.cs.frame) + list(map(int,self.order[v[::-1]]))

    def dfs(self, start):
        rooted = set()
        per = self.per

        def rec(chosen, counts, allowed, stabilizer):
            lo = chosen[-1]
            remaining = allowed & -(1 << lo)
            while remaining:
                bit = remaining & -remaining
                c = bit.bit_length()-1
                orbit = per[stabilizer,c]
                if len(orbit) > 1:
                    for cc in set(orbit.tolist()):
                        remaining &= ~(1 << cc)
                else:
                    remaining ^= bit
                if c != orbit.min():
                    continue
                seq = chosen + [c]
                if len(seq) == 5:
                    rooted.add(self.rootmin(seq))
                else:
                    nc, al = self.advance(c, counts, allowed)
                    rec(seq, nc, al, stabilizer[orbit == c])
        if (self.base >> start) & 1:
            nc, al = self.advance(start, self.initial, self.base)
            rec([start], nc, al, np.flatnonzero(per[:, start] == start))
        return sorted(rooted)

    def unrooted(self, conf):
        """Return every marked-frame type. Choose any one orientation per triple: remaining ambiguity is H."""
        vals = self.g.E[conf, 1:]
        forms = set()
        coef = np.arange(64)[:,None] >> np.arange(6) & 1
        for s in it.combinations(range(8),3):
            basis = vals[list(s),:2].ravel()
            mp = np.bitwise_xor.reduce(coef*basis,axis=1)
            if len(set(mp.tolist())) < 64:
                continue
            inv = np.argsort(mp)
            others = [j for j in range(8) if j not in s]
            rr = self.rank[self.img(inv,self.g.E[np.array(conf)[others]])]
            forms.add(self.rootmin(rr))
        return forms

    def invariant(self, conf):
        # Weight spectrum, refined by the spectra after deleting each site.
        inc = self.g.inc[conf].astype(np.int8)
        z = inc.sum(axis=0)
        return tuple(sorted(tuple(np.bincount(z-row,minlength=4)) for row in inc))

    def run(self):
        assert not r.frame_free_possible(8,4,2,6,4)
        rooted = set()
        for i in self.cs.rep_ranks:
            path = HERE / f'root_{i}.json'
            if not path.exists():
                store(path.name,self.dfs(i))
            rooted.update(json.loads(path.read_text()))
            print('root',i,'cumulative',len(rooted), flush=True)
        buckets = {}
        for key in rooted:
            inv = self.invariant(self.decode(key))
            buckets.setdefault(inv,set()).add(key)
        print('invariants',len(buckets), 'rooted',len(rooted),flush=True)
        path = HERE/'classes.jsonl'
        done = set()
        if path.exists():
            for line in path.read_text().splitlines():
                done.update(json.loads(line)['forms'])
        total = 0
        for bucket in sorted(buckets.values(),key=min):
            todo = bucket - done
            while todo:
                key = min(todo)
                conf = self.decode(key)
                forms = self.unrooted(conf)
                assert key in forms and forms <= bucket and forms.isdisjoint(done)
                with path.open('a') as f:
                    f.write(json.dumps(dict(key=key, conf=conf, forms=sorted(forms)))+'\n')
                done.update(forms)
                todo -= forms
                total += 1
                if total % 100 == 0:
                    print('classified', total, len(done), flush=True)
        assert done == rooted
        store('census_summary.json',dict(rooted=len(rooted),invariant_buckets=len(buckets),
              classes=len(path.read_text().splitlines()),frame_free=False))
        print((HERE/'census_summary.json').read_text(), flush=True)


if __name__ == '__main__':
    warm()
    if '--warm-only' not in sys.argv:
        Census().run()
