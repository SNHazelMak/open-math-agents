"""Exact logical-Pauli screening followed by a bounded graph-code minimax."""
import hashlib
import itertools as it
import json
import math
import os
from pathlib import Path
import sys
import time

import numpy as np
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parents[3]
OUT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from engine.core import Problem

P = Problem(8, 4)
CUTS = list(it.combinations(range(7), 3))
N = 1 << 14
Q = np.arange(N)
PAR = np.array([i.bit_count() & 1 for i in Q], dtype=int)
SIGN = 1 - 2 * PAR
BASE = "teams\\d143c3b2-e525-48b3-95a2-fe78699b0ee4\\h12-gcws\\h12.py"
SMOKE = "--smoke" in sys.argv
CMD = " ".join(["python", "-B", BASE, *sys.argv[1:]])
RNG = np.random.default_rng(1284)
best = 2*math.sqrt(3)-3


def log(**fields):
    with (OUT / ("smoke.jsonl" if SMOKE else "progress.jsonl")).open("a") as f:
        f.write(json.dumps(fields) + "\n")


def note(label, text):
    with (OUT / "notebook.md").open("a", encoding="utf-8") as f:
        f.write(f"\n- **{label}** {text} Reproduce: `{CMD}`.\n")


def graph(code):
    rows = [0]*14
    for i, d, a, b in it.product(range(7), range(1,4), range(2), range(2)):
        if code >> (4*(d-1)+2*a+b) & 1:
            p, q = 2*i+a, 2*((i+d)%7)+b
            rows[p] |= 1 << q
            rows[q] |= 1 << p
    return rows


def rank(rows):
    piv = {}
    for x in rows:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x
    return len(piv)


def ame(rows):
    for c in CUTS:
        if c[0] != 0:
            continue  # cyclic invariance
        mask = sum(3 << (2*p) for p in c)
        if rank([rows[2*p+a] & ~mask for p in c for a in range(2)]) != 6:
            return False
    return True


def spread(v, bits):
    return sum(((v >> i) & 1) << b for i,b in enumerate(bits))


def pack(v, bits):
    return sum(((v >> b) & 1) << i for i,b in enumerate(bits))


def graph_data(rows):
    gx = np.zeros(N, dtype=int)
    ph = np.ones(N, dtype=int)
    for i,r in enumerate(rows):
        on = (Q >> i) & 1
        gx ^= on*r
        ph *= 1 - 2*on*PAR[Q & r & ((1<<i)-1)]
    return gx, ph


def errors():
    v = np.arange(64)
    out = []
    for c in CUTS:
        bits = [2*p+a for p in c for a in (0,1)]
        u = spread(v,bits)
        out.append((np.repeat(u,64), np.tile(u,64)))
    assert len(set(int(v) for x,z in out for v in x*N+z)) == 122956
    return out


def histogram(gx, deleted, errs):
    k = len(deleted)
    B = 1 << (14-k)
    keep = [b for b in range(14) if b not in deleted]
    keepmap, delmap = pack(Q,keep), pack(Q,deleted)
    h = []
    for x,z in errs:
        s = gx[x]^z
        key = (keepmap[s] << (2*k)) + (delmap[x] << k) + delmap[s]
        h.append(np.bincount(key,minlength=B << (2*k)).reshape(B,-1).astype(np.uint8))
    return np.array(h), keep


def paulis(k):
    l = 1 << k
    v = np.arange(l)
    mats = np.zeros((l*l,l,l), complex)
    for z,x in it.product(range(l),repeat=2):
        mats[z*l+x,v^x,v] = 1j**((x&z).bit_count()) * SIGN[z&v]
    idx = np.arange(l*l)
    signs = SIGN[((idx[:,None]>>k)&idx[None,:]) ^ ((idx[:,None] & (l-1)) & (idx[None,:]>>k))]
    return mats, signs


def expand(phi, labels, keep, deleted, ph):
    state = np.empty((4,N),complex)
    for i,s in enumerate(labels):
        words = spread(int(s),keep) ^ spread(np.arange(phi.shape[1]),deleted)
        state[i] = ph * (phi[i] @ SIGN[Q[None,:]&words[:,None]]) / np.sqrt(N)/2
    return state.reshape(P.shape)


def coefficients(h, labels, signs):
    labels = np.asarray(labels)
    l = math.isqrt(len(signs))
    return (h[:,labels[:,None]^labels[None,:],:] @ signs)/(4*l)


def calc(v, mats, coef, tau):
    raw = v.view(complex).reshape(4,-1)
    norm = np.linalg.norm(raw, axis=1,keepdims=True)
    phi = raw / norm
    pp = np.einsum("mab,ib->ima", mats,phi)
    a = np.einsum("ia,ima->im",phi.conj(),pp).real
    ca = np.einsum("cijm,jm->cim",coef,a)
    e = np.einsum("im,cim->c",a,ca)-1
    w = np.exp((e-e.max())/tau)
    val = e.max()+tau*np.log(w.sum())
    grad = 4*np.einsum("c,cim,ima->ia",w/w.sum(),ca,pp)
    grad = (grad - phi*np.sum(phi.conj()*grad,axis=1,keepdims=True).real)/norm
    return val, np.ascontiguousarray(grad).view(float).ravel(), e


def save(state, **info):
    global best
    state = state/np.linalg.norm(state)
    score = P.metrics(state)["max_err"]
    if score < best:
        tmp = OUT / "new.npy"
        np.save(tmp,state)
        os.replace(tmp,OUT/"best_state.npy")
        best = score
        note("verified",f"Normalized {info['stage']} candidate re-scored {score:.16g} and atomically saved (replaced only on improvement); identifiers in progress.jsonl.")
    log(score=score,fingerprint=hashlib.sha256(state.tobytes()).hexdigest()[:20],**info)
    return score


def random_phi(l):
    p = RNG.normal(size=(4,l)) + 1j*RNG.normal(size=(4,l))
    return p/np.linalg.norm(p,axis=1,keepdims=True)


def control(h,keep,deleted,gx,ph,errs):
    l = 1<<len(deleted)
    mats,signs = paulis(len(deleted))
    labels = [0,1,2,4]
    phi = random_phi(l)
    v = phi.view(float).ravel()
    coef = coefficients(h,labels,signs)
    _,g,e = calc(v,mats,coef,.1)
    state = expand(phi,labels,keep,deleted,ph)
    actual = P.metrics(state)["max_err"]
    assert abs(actual-np.sqrt(max(e))) < 1e-10
    t = RNG.normal(size=len(v))
    fd = (calc(v+1e-6*t,mats,coef,.1)[0]-calc(v-1e-6*t,mats,coef,.1)[0])/2e-6
    assert abs(fd-g@t)<1e-6
    # Independent physical action in the graph basis, including off-diagonal phases.
    x,z = (int(a[1345]) for a in errs[4])
    s = gx[x]^z
    target = int(pack(s,keep))
    source = 3
    u = expand(phi,[source,source^target,2,4],keep,deleted,ph).reshape(4,N)*2
    phys = np.vdot(u[1], SIGN[Q&z][Q^x]*u[0,Q^x])
    logical = np.vdot(phi[1],mats[int(pack(x,deleted))*l+int(pack(s,deleted))]@phi[0])
    assert abs(abs(phys)-abs(logical)) < 1e-11


def shortlist(ranks, h, k):
    # An orthocomplement of dimension one contains only a multiple of an
    # invertible Pauli, never the required rank-one transition operator.
    viable = ranks <= (1<<(2*k))-2
    viable[0] = False
    ids = np.flatnonzero(viable)
    count = 0
    picks = []
    density = h.astype(np.int32).sum(axis=(0,2))
    available = len(ids)
    if available > 192 and "--all-labels" not in sys.argv:
        ids = np.sort(np.unique(np.r_[ids[np.argsort(density[ids],kind="stable")[:128]],
                                      RNG.choice(ids,64,replace=False)]))
    for a in ids:
        bs = ids[(ids>a)&viable[ids^a]]
        for b in bs:
            cs = bs[(bs>b)&viable[bs^b]&(bs!=(a^b))]
            count += len(cs)
            if len(cs):
                costs = density[cs]+density[cs^a]+density[cs^b]
                for j in np.argsort(costs)[:2]:
                    picks.append((int(costs[j]+density[a]+density[b]+density[a^b]),(0,int(a),int(b),int(cs[j]))))
        if len(picks)>100:
            picks = sorted(picks)[:24]
    return count, sorted(picks)[:6],len(ids),available


def main():
    all_codes = [c for c in range(4096) if ame(graph(c))]
    assert len(all_codes)==770
    errs = errors()
    if not SMOKE:
        # Full-basis coverage is cheaper than enumerating logical pairs.
        ncovered = 0
        x,z = (np.concatenate(a) for a in zip(*errs))
        for code in all_codes:
            gx,_ = graph_data(graph(code))
            seen = np.zeros(N,bool)
            seen[gx[x]^z] = True
            ncovered += int(seen.all())
        note("verified", f"Single-site filter obstruction applies to {ncovered} of the {len(all_codes)} AME circulant base graphs: the low-weight orbit spans all graph words.")
    shortlist_all = []
    for code in (all_codes[0],all_codes[len(all_codes)//2],all_codes[-1]):
        gx,ph = graph_data(graph(code))
        covered = np.zeros(N,bool)
        for x,z in errs:
            covered[gx[x]^z] = True
        if covered.all():
            note("verified",f"Graph {code}: low-weight physical Paulis hit all {N} full graph syndromes. For generator deletions confined to one site exact AME is impossible by the single-site filter argument, irrespective of label choices.")
        for deleted in [(0,), (0,1), (0,2)]:
            k = len(deleted)
            h,keep = histogram(gx,deleted,errs)
            control(h,keep,deleted,gx,ph,errs)
            log(controls="passed",graph=code,deleted=deleted)
            ranks = (h.max(axis=0)>0).sum(axis=1)
            freq = np.bincount(ranks[1:], minlength=4**k+1).tolist()
            count,picks,nids,available = shortlist(ranks,h,k)
            log(graph=code,deletions=deleted,rank_hist=freq,screened_labels=nids,eligible_labels=available,screened_nonaffine_survivors=count)
            note("verified", f"Graph {code}, deleted generators {deleted}: nonzero XOR-syndrome rank histogram (index = rank) {freq}; among {nids} screened labels from {available} eligible differences, {count} anchored sorted non-affine quadruples survive the two pair-rank obstructions.")
            if picks:
                shortlist_all.append((code,deleted,picks))
            if "--first-only" in sys.argv:
                return
            if SMOKE and k==2:
                return
    if not shortlist_all:
        note("verified","All screened non-affine quartets are obstructed; this does not exclude untested quartets or bound approximate scores.")
        return
    optimize(shortlist_all,errs)


def optimize(pool,errs):
    record = (float("inf"),None)
    release_by = time.monotonic()+18*60
    for code,deleted,picks in pool:
        gx,ph = graph_data(graph(code))
        h,keep = histogram(gx,deleted,errs)
        mats,signs = paulis(len(deleted))
        _,aff = picks[0]
        controls = [(0,(0,aff[1],aff[2],aff[1]^aff[2]))]
        for _,labels in picks+controls:
            coef = coefficients(h,labels,signs)
            for start in range(4):
                v = random_phi(len(mats[0])).view(float).ravel()
                for tau in (.02,.002,.00015):
                    res = minimize(lambda v:calc(v,mats,coef,tau)[:2],v,jac=True,
                                   method="L-BFGS-B",options={"maxiter":100,"ftol":1e-12})
                    v = res.x
                p = v.view(complex).reshape(4,-1)
                state = expand(p/np.linalg.norm(p,axis=1,keepdims=True),labels,keep,deleted,ph)
                score = save(state,stage="logical",graph=code,deleted=deleted,labels=labels,start=start)
                if score<record[0]:
                    record = (score,state)
                if time.monotonic() >= release_by:
                    note("numerical",f"Logical time budget reached; releasing best measured score {record[0]:.15g}.")
                    release(record[1])
                    return
        note("numerical",f"Completed graph {code}, deletions {deleted}; running best measured score {record[0]:.15g}; per-start floors, labels and fingerprints in progress.jsonl.")
    release(record[1])


def release(state):
    # Smooth max of squared flattening residuals; scores only via engine.metrics.
    for tau in (.04,.008,.001):
        def fg(v):
            u = v.view(complex).reshape(P.shape)
            n = np.linalg.norm(u)
            u = u/n
            energies,grads = [],[]
            for cut in P.cuts:
                m = P.flatten(u,cut)
                r = m@m.conj().T
                energies.append(P.D*np.vdot(r,r).real-1)
                grads.append(P.unflatten(4*P.D*(r@m),cut))
            e = np.array(energies)
            w = np.exp((e-max(e))/tau)
            g = sum(a*b for a,b in zip(w/w.sum(),grads))
            g = (g-u*np.vdot(u,g).real)/n
            return max(e)+tau*np.log(w.sum()),np.ascontiguousarray(g).view(float).ravel()
        def callback(v):
            save(v.view(complex).reshape(P.shape),stage="released",tau=tau)
        res = minimize(fg,np.ascontiguousarray(state).view(float).ravel(),jac=True,callback=callback,
                       method="L-BFGS-B",options={"maxiter":150,"maxcor":4})
        state = res.x.view(complex).reshape(P.shape)


if __name__=="__main__":
    main()
