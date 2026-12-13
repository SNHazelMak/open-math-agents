"""Blind twisted-character census; run from research/ame84."""
import argparse
import csv
import itertools as it
import json
import math
import os
from pathlib import Path
import sys
import time
from collections import defaultdict
from fractions import Fraction

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from engine.core import Problem

P = Problem(8, 4)
TYPES = [(8,), (6, 2), (4, 4), (3, 3, 1, 1), (2, 2, 2, 2), (7, 1), (5, 1, 1, 1)]
DIAG = dict(I=[0, 0, 0, 0], A=[0, 0, 2, 2], Q=[0, 1, 2, 3])
WORDS = np.arange(65536, dtype=np.int32)
DIG = np.array(np.unravel_index(WORDS, P.shape), dtype=np.int8)
RNG = np.random.default_rng(515203)
def score(s):
    return P.metrics(s.reshape(P.shape).astype(complex))["max_err"]


class Layout:
    def __init__(self, lengths):
        self.lengths = lengths
        self.order = 4 * math.lcm(*lengths)
        self.starts = np.cumsum((0,) + lengths[:-1])
        self.pi = np.concatenate([np.roll(np.arange(a, a+n), -1)
                                  for a, n in zip(self.starts, lengths)])
        self.dest = np.ravel_multi_index(DIG[np.argsort(self.pi)], P.shape)
        w = WORDS.copy()
        lo = w.copy()
        for _ in range(self.order // 4 - 1):
            w = self.dest[w]
            lo = np.minimum(lo, w)
        roots = WORDS[lo == WORDS]
        self.groups = []
        for length in np.unique(np.bincount(lo)[roots]):
            r = roots[np.bincount(lo)[roots] == length]
            mat = [r]
            for _ in range(length - 1):
                mat.append(self.dest[mat[-1]])
            self.groups.append(np.array(mat, dtype=np.int32).T.copy())
        self.cuts, seen = [], set()
        for cut in P.cuts:
            c = tuple(cut[0])
            if c in seen:
                continue
            start = len(seen)
            for _ in range(self.order // 4):
                c = tuple(sorted(self.pi[list(c)]))
                if 0 not in c:
                    c = tuple(i for i in range(8) if i not in c)
                seen.add(c)
            self.cuts.append((cut, len(seen)-start))
        assert sum(w for _, w in self.cuts) == 35

    def phases(self, labels):
        ph = sum(np.array(DIAG[l], np.int8)[DIG[a]] for a, l in zip(self.starts, labels))
        groups = []
        for mat in self.groups:
            # phase attached to arrival word, not departure word
            v = np.cumsum(ph[mat], axis=1, dtype=np.int16)
            groups.append((mat, (v[:, -1] % 4), (v-v[:, :1]) % 4))
        return groups

    def dimensions(self, groups):
        j = np.arange(self.order)
        dim = sum(n*((j*mat.shape[1]-h*(self.order//4)) % self.order == 0)
                  for mat, hol, _ in groups for h,n in enumerate(np.bincount(hol)))
        assert dim.sum() == 65536
        return dim

    def charge_blocks(self, labels, j):
        # T**lcm(cycles) is diagonal. Row charge plus column charge equals j mod 4.
        charge = np.concatenate([np.tile((self.order//(4*n))*np.array(DIAG[l]), (n,1))
                                 for l,n in zip(labels,self.lengths)])
        if not np.any(charge % 4):
            return None
        out = []
        digits = np.array(np.unravel_index(np.arange(256), (4,)*4))
        for (rows, cols),_ in self.cuts:
            row, col = ((charge[np.array(c)[:,None],digits].sum(axis=0))%4 for c in (rows,cols))
            words = WORDS.reshape(P.shape).transpose(rows+cols).reshape(256,256)
            groups = defaultdict(list)
            for h in range(4):
                ix = words[np.ix_(row==h, col==(j-h)%4)]
                if ix.size:
                    groups[ix.shape].append(ix)
            out.append([np.stack(ix) for ix in groups.values()])
        return out


class Basis:
    def __init__(self, layout, groups, j):
        words, weights, sizes = [], [], []
        for mat, hol, cumul in groups:
            n = mat.shape[1]
            keep = ((j*n - hol.astype(int)*(layout.order//4)) % layout.order == 0)
            if not np.any(keep):
                continue
            words.extend([mat[keep].ravel()])
            z = cumul[keep]/4 - j*np.arange(n)/layout.order
            weights.append((np.exp(2j*np.pi*z)/math.sqrt(n)).astype('F').ravel())
            sizes.append(np.full(keep.sum(), n, np.int32))
        self.words, self.weights = np.concatenate(words), np.concatenate(weights)
        sizes = np.concatenate(sizes)
        self.start = np.cumsum(sizes)-sizes
        self.ids = np.repeat(np.arange(len(sizes)), sizes)
        self.dim = len(sizes)

    def expand(self, z):
        s = np.zeros(65536, dtype='F')
        s[self.words] = self.weights*z[self.ids]
        return s.reshape(P.shape)

    def adj(self, s):
        return np.add.reduceat(self.weights.conj()*s.ravel()[self.words], self.start)


def rank_caps(L, labels):
    """Upper bound Schmidt rank from spectra of first power preserving each oriented cut."""
    caps = np.full(L.order,256)
    witness = ['']*L.order
    digits = np.array(np.unravel_index(np.arange(256),(4,)*4))
    for (rows,cols),_ in L.cuts:
        perm = np.arange(8)
        charge = np.zeros((8,4),int)
        for p in range(1,L.order//4+1):
            perm = L.pi[perm]
            inv = np.argsort(perm)
            for a,l in zip(L.starts,labels):
                charge[inv[a]] += DIAG[l]
            if set(perm[rows]) == set(rows):
                break
        order = L.order//p
        def spectrum(sites):
            dest = np.ravel_multi_index(digits[[sites.index(inv[a]) for a in sites]],(4,)*4)
            phase = charge[np.array(sites)[:,None],digits].sum(axis=0)
            seen = set()
            hist = defaultdict(int)
            for x in range(256):
                if x in seen:
                    continue
                k=h=0
                while x not in seen:
                    seen.add(x)
                    h += phase[x]
                    k += 1
                    x = int(dest[x])
                hist[k,h%4] += 1
            a = np.arange(order)
            return sum(n*((a*k-h*(order//4))%order==0) for (k,h),n in hist.items())
        left, right = spectrum(rows), spectrum(cols)
        assert left.sum()==right.sum()==256
        cap = np.minimum(left,right[(np.arange(L.order)[:,None]-np.arange(order))%order]).sum(axis=1)
        for j in np.flatnonzero(cap<caps):
            witness[j] = ''.join(map(str,rows)) + f'@{p}'
        caps = np.minimum(caps,cap)
    return caps,witness


def inventory(layouts):
    tasks = defaultdict(list)
    bounds = {}
    with (HERE/'sectors.tsv').open('w', newline='') as f:
        wr = csv.writer(f, delimiter='\t')
        wr.writerow(['cycles','twists','mu_turns','dimension','canonical_twists','canonical_mu_turns',
                     'rank_cap','canonical_cut@power'])
        for ci, L in enumerate(layouts):
            cache = {}
            for raw in it.product('IAQB', repeat=len(L.lengths)):
                lab = tuple('A' if x=='B' else x for x in raw)
                lab = tuple(y for _, block in it.groupby(zip(L.lengths,lab), key=lambda x:x[0])
                            for y in sorted(z[1] for z in block))
                if lab not in cache:
                    dims = L.dimensions(L.phases(lab))
                    caps,witness = rank_caps(L,lab)
                    step = L.order//(4 if 'Q' in lab else 2 if 'A' in lab else 1)
                    reps = sorted({min(j%step,(-j)%step) for j in np.flatnonzero(dims)})
                    tasks[ci].extend((lab,j,int(dims[j])) for j in reps)
                    bounds.update({(ci,lab,j):int(caps[j]) for j in reps})
                    cache[lab] = (dims, step, caps, witness)
                dims, step, caps, witness = cache[lab]
                for j in np.flatnonzero(dims):
                    k = min(j%step,(-j)%step)
                    assert dims[k] == dims[j]
                    assert caps[k] == caps[j]
                    wr.writerow([L.lengths,''.join(raw),str(Fraction(int(j),L.order)),dims[j],
                                 ''.join(lab),str(Fraction(int(k),L.order)),caps[j],witness[j]])
    for ci, batch in tasks.items():
        RNG.shuffle(batch)
        # Guarantee an actual twist in the first round, rather than a plain permutation.
        i = next(i for i,(l,j,d) in enumerate(batch) if 'Q' in l and j)
        batch[i], batch[0] = batch[0], batch[i]
        batch.sort(key=lambda t:bounds[ci,t[0],t[1]]<=210)
    return tasks


def normalize(x):
    return x / np.linalg.norm(x)


def random_z(n):
    return (RNG.standard_normal(n, dtype='f')+1j*RNG.standard_normal(n, dtype='f'))


def triple_fingerprint(s):
    s = normalize(s.astype(complex)).reshape(P.shape)
    out = {}
    for t in it.combinations(range(8),3):
        m = s.transpose(t+tuple(i for i in range(8) if i not in t)).reshape(64,-1)
        defect = 8*np.linalg.norm(m@m.conj().T - np.eye(64)/64)
        if defect > 1e-5:
            out[''.join(map(str,t))] = round(float(defect),7)
    return out


def quantities(s, cuts, blocks=None):
    values, mats, grams = [], [], []
    for i,(cut, _) in enumerate(cuts):
        if blocks is None:
            m = np.ascontiguousarray(P.flatten(s, cut))
            gram = m@m.conj().T
            trace = np.vdot(gram,gram).real
        else:
            m = [s.ravel()[ix] for ix in blocks[i]]
            gram = [a@a.conj().swapaxes(-1,-2) for a in m]
            trace = sum(np.vdot(a,a).real for a in gram)
        mats.append(m)
        grams.append(gram)
        values.append(256*trace-1.)
    return np.array(values, dtype=float), mats, grams


def objective(values, beta, mult):
    if beta is None:
        return values.max()
    a = values.max()
    return a + np.log(np.dot(mult, np.exp(beta*(values-a)))/sum(mult))/beta


def descend(z, basis, cuts, steps, check, blocks=None):
    expand = (lambda x: x.reshape(P.shape)) if basis is None else basis.expand
    adj = np.ravel if basis is None else basis.adj
    mult = np.array([w for _,w in cuts])
    z = normalize(z)
    s = expand(z)
    q, mats, grams = quantities(s, cuts, blocks)
    best_q, best = max(q), z.copy()
    eta = 0.7
    for k in range(steps):
        # Last third: proximal bundle direction, accepted against the exact max.
        beta = (7. if k < steps//3 else 40.) if k < 2*steps//3 else None
        def add_cut(g,i,weight):
            scale = np.float32(1024.*weight)
            if blocks is None:
                g[:] += P.unflatten(scale*(grams[i]@mats[i]),cuts[i][0])
            else:
                for ix,a,m in zip(blocks[i],grams[i],mats[i]):
                    g.ravel()[ix] += scale*(a@m)
        if beta is not None:
            weights = mult*np.exp(beta*(q-max(q)))
            weights /= weights.sum()
            g = np.zeros(P.shape,dtype=z.dtype)
            for i in np.flatnonzero(weights > 1.e-8):
                add_cut(g,i,weights[i])
            grad = adj(g)
            grad -= z*np.vdot(z,grad).real
        else:
            idx = np.argsort(-q)[:8]
            idx = idx[q[idx] >= max(q)-.05]
            cols = np.empty((len(idx),len(z)),dtype=z.dtype)
            for a,i in enumerate(idx):
                g = np.zeros(P.shape,dtype=z.dtype)
                add_cut(g,i,1.)
                cols[a] = adj(g)
                cols[a] -= z*np.vdot(z,cols[a]).real
            gram = (cols@cols.conj().T).real.astype(float)
            gap = (max(q)-q[idx])/max(eta,1e-8)
            w = np.zeros(len(idx))
            w[0] = 1.
            for _ in range(24):
                gw = gram@w
                i = np.argmin(gw+gap)
                den = gram[i,i]-2*gw[i]+w@gw
                alpha = np.clip((w@(gw+gap)-gw[i]-gap[i])/max(den,1e-10),0.,1.)
                w *= 1-alpha
                w[i] += alpha
            grad = w.astype('f')@cols
        old = objective(q,beta,mult)
        trials = 0
        while trials < 6:
            new = normalize(z-eta*grad)
            s2 = expand(new)
            q2,m2,g2 = quantities(s2,cuts,blocks)
            if objective(q2,beta,mult) < old:
                z,s,q,mats,grams = new,s2,q2,m2,g2
                if max(q) < best_q:
                    best_q, best = max(q), z.copy()
                    if best_q < check.threshold**2 + 5e-6:
                        check(s)
                eta = min(3., eta*1.35)
                break
            eta *= .48
            trials += 1
        if trials == 6 and beta is None:
            break
    return expand(best)


class Record:
    def __init__(self, smoke):
        s = np.load(ROOT/'evo'/'best_state.npy', allow_pickle=False)
        self.threshold = score(s)
        if not smoke:
            self.save(s)

    def save(self,s):
        path = HERE/'state.part'
        with path.open('wb') as f:
            np.save(f,normalize(s.astype(complex)).reshape(P.shape))
        os.replace(path,HERE/'best_state.npy')

    def __call__(self,s):
        v = score(s)
        if v < self.threshold:
            self.threshold = v
            self.save(s)
        return v


def audit(layouts,tasks):
    with (HERE/'audit.jsonl').open('w') as f:
        for ci, L in enumerate(layouts):
            samples = [tasks[ci][0],tasks[ci][-1]]
            for lab,j,dim in samples:
                basis = Basis(L,L.phases(lab),j)
                z = normalize(random_z(dim))
                s = basis.expand(z)
                costs,*_ = quantities(s,L.cuts,L.charge_blocks(lab,j))
                v = score(s)
                assert abs(math.sqrt(max(costs))-v) < 1e-5
                cap,wit = rank_caps(L,lab)
                rank = None
                if wit[j]:
                    t = [int(a) for a in wit[j].split('@')[0]]
                    m = P.flatten(s,(t,[a for a in range(8) if a not in t]))
                    rank = int(np.sum(np.linalg.svd(m.astype(complex),compute_uv=False)>1e-7))
                    assert rank <= cap[j]
                print(json.dumps(dict(type=L.lengths,twists=lab,j=int(j),dim=int(dim),
                                      engine=v,rank=rank,cap=int(cap[j]))),file=f)


def main(smoke, pilot=False, checks=False):
    elapsed = time.monotonic
    start = elapsed()
    layouts = [Layout(t) for t in TYPES]
    tasks = inventory(layouts)
    if checks:
        audit(layouts,tasks)
        return
    record = Record(smoke or pilot)
    logfile = HERE/('smoke.jsonl' if smoke else 'pilot.jsonl' if pilot else 'endpoints.jsonl')
    nb = HERE/'notebook.md'
    def log(row):
        with logfile.open('a') as f:
            print(json.dumps(row),file=f)
    rows = {(ci,lab,j):[str(TYPES[ci]),''.join(lab),str(Fraction(int(j),layouts[ci].order)),
                        dim,None,None,None,None] for ci,items in tasks.items() for lab,j,dim in items}
    def update():
        if smoke or pilot:
            return
        path = HERE/'census.part'
        with path.open('w',newline='') as f:
            wr = csv.writer(f,delimiter='\t')
            wr.writerow(['cycles','twists','mu_turns','dimension','restricted_floor','restricted_nonmax_triples',
                         'release_floor','release_nonmax_triples'])
            wr.writerows(rows.values())
        os.replace(path,HERE/'census.tsv')
    update()
    log(dict(event='start',canonical_counts=list(map(len,tasks.values())),incumbent=record.threshold))
    global_best = float('inf')
    fullcuts = [(c,1) for c in P.cuts]
    for roundno, group in enumerate(it.zip_longest(*tasks.values())):
        for ci, item in enumerate(group):
            if item is None:
                continue
            L = layouts[ci]
            lab, j, dim = item
            b = Basis(L,L.phases(lab),j)
            blocks = L.charge_blocks(lab,j)
            assert dim == b.dim
            key = dict(cycles=L.lengths,twists=''.join(lab),mu_turns=str(Fraction(int(j),L.order)),
                       dim=dim,round=roundno)
            steps = 3 if smoke else 28
            champ, val = None, float('inf')
            for restart in range(2 if smoke else 3):
                z = normalize(random_z(dim))
                if smoke:
                    s = b.expand(z)
                    ph = sum(np.array(DIAG[l])[DIG[a]] for a,l in zip(L.starts,lab))
                    resid = np.max(np.abs((1j**ph[L.dest])*s.ravel()-
                                          np.exp(2j*np.pi*j/L.order)*s.ravel()[L.dest]))
                    assert resid < 2e-7 and np.linalg.norm(b.adj(s)-z)<2e-6
                    dense,*_ = quantities(s,L.cuts)
                    packed,*_ = quantities(s,L.cuts,blocks)
                    assert np.max(np.abs(dense-packed))<2e-5
                    log(dict(**key,basis_residual=float(resid),
                             packed_difference=float(np.max(np.abs(dense-packed)))))
                s = descend(z,b,L.cuts,steps,record,blocks)
                v = record(s)
                fp = triple_fingerprint(s)
                log(dict(**key,stage='restricted',restart=restart,steps_budget=steps,
                         floor=v,nonmax_triples=fp,seconds=elapsed()-start))
                if v < val:
                    champ,val = s,v
                    rows[ci,lab,j][4:6] = [val,json.dumps(fp,separators=(',',':'))]
                    update()
            # Break the eigen-equation explicitly; without noise the full-space gradient
            # of the invariant objective can remain in V for the entire "release".
            eps = 0.012
            seed = normalize(champ.ravel()+eps*normalize(random_z(65536)))
            s = descend(seed,None,fullcuts,3 if smoke else 16,record)
            rv = record(s)
            fp = triple_fingerprint(s)
            log(dict(**key,stage='released',floor=rv,restricted_floor=val,
                     nonmax_triples=fp,seconds=elapsed()-start))
            rows[ci,lab,j][6:] = [rv,json.dumps(fp,separators=(',',':'))]
            update()
            if val < global_best:
                global_best = val
                with nb.open('a') as f:
                    print(f"\n- Numerical ({'smoke' if smoke else 'pilot' if pilot else 'job'}, seed 515203): "
                          f"{key}, best restricted endpoint {val:.12g}, engine re-score. "
                          f"Reproduce with `python -B {Path(__file__).relative_to(ROOT)}"
                          f"{' --smoke' if smoke else ' --pilot' if pilot else ''}`.",file=f)
            if smoke or pilot or elapsed()-start >= 2590:
                return


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--smoke',action='store_true')
    parser.add_argument('--pilot',action='store_true')
    parser.add_argument('--audit',action='store_true')
    args = parser.parse_args()
    with (HERE/'errors.log').open('a', buffering=1) as err:
        sys.stderr = err
        try:
            main(args.smoke,args.pilot,args.audit)
        except Exception:
            import traceback
            traceback.print_exc(file=err)
            raise SystemExit(1)
