"""Symmetry-restricted primal *construction*, not a valid dual symmetry reduction."""
import argparse
import gzip
import json
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy import linalg as la

from orbit_lp import (G, Q, bad_labels, form, histogram, histograms, kernels, poly,
                      trans, typ)


def classes():
    # Diagonal transvections preserving G and exchange of the opposite sites.
    transformations = [[a^(v if form(v,a) else 0) for a in range(16)]
                       for v in range(1,16) if not form(v,G)]
    unseen = set(product(range(16), repeat=2))
    cells = []
    while unseen:
        seed = min(unseen)
        orbit = {seed}
        stack = [seed]
        while stack:
            a,b = stack.pop()
            for c in [(b,a),*((g[a],g[b]) for g in transformations)]:
                if c not in orbit:
                    orbit.add(c)
                    stack.append(c)
        cells.append(sorted(orbit))
        unseen -= orbit
    pair = {p:i for i,C in enumerate(cells) for p in C}
    def row(p,shadow):
        return tuple(sum((-1)**(form(p[0],a)^form(p[1],b)^
                         ((trans(a)^trans(b)) if shadow else 0)) for a,b in C)
                     for C in cells)
    f = [row(C[0],False) for C in cells]
    assert all(f[pair[p]]==row(p,False) for p in pair)
    values = {p:row(p,True) for p in pair}
    s = sorted(set(values.values()))
    shadow = {p:s.index(v) for p,v in values.items()}
    return cells, pair, shadow, np.array(f), np.array(s)


def problem(n_pairs):
    F,S,st = kernels()
    cells, pair, bs, PF, PS = classes()
    stations = [(0,2),(4,6),(1,3),(5,7)][:n_pairs]
    rest = sorted(set(range(8))-set(sum((list(r) for r in stations),[])))
    ns = len(rest)
    ph = list(histograms(n_pairs,len(cells)))
    rh = list(histograms(ns,4))
    s_ph = list(histograms(n_pairs,len(PS)))
    r_hist = {h:i for i,h in enumerate(rh)}
    p_hist = {h:i for i,h in enumerate(ph)}
    sp_hist = {h:i for i,h in enumerate(s_ph)}
    def idx(w,shadow):
        if shadow:
            p = histogram((bs[w[a],w[b]] for a,b in stations),len(PS))
            r = histogram((st[w[a]] for a in rest),4)
            return sp_hist[p]*len(rh)+r_hist[r]
        p = histogram((pair[w[a],w[b]] for a,b in stations),len(cells))
        r = histogram((typ(w[a]) for a in rest),4)
        return p_hist[p]*len(rh)+r_hist[r]
    bad_a, bad_b = set(),set()
    for w,a,b in bad_labels():
        if a: bad_a.add(idx(w,False))
        if b: bad_b.add(idx(w,True))
    rp = [C[0] for C in cells]
    flip = [pair[a^G,b^G] for a,b in rp]
    assert len(set(flip)) == len(cells)
    anchor = idx((0,)*8,False)
    keys, group = [],[]
    for i,p in enumerate(ph):
        pw = [a for k,count in enumerate(p) for _ in range(count) for a in rp[k]]
        for j,r in enumerate(rh):
            full = np.array(r)+np.array(histogram(map(typ,pw),4))
            if ((full[0]!=8 and full[1]!=8 and
                 (full[3]%2 or max(full[:2])>=4)) or i*len(rh)+j in bad_a):
                group.append(None)
                continue
            k = p_hist[tuple(p[flip[t]] for t in range(len(p)))]*len(rh)+r_hist[(r[1],r[0],r[2],r[3])]
            key = min(i*len(rh)+j,k)
            if key not in keys:
                keys.append(key)
            group.append(key)
    # If one translate of a class was killed, kill both.
    for i in bad_a:
        p,r = ph[i//len(rh)],rh[i%len(rh)]
        k = p_hist[tuple(p[flip[t]] for t in range(len(p)))]*len(rh)+r_hist[(r[1],r[0],r[2],r[3])]
        if group[k] is not None:
            keys.remove(group[k])
            group[k]=None
    keys = sorted(keys)
    cols = [[i for i,k in enumerate(group) if k==key] for key in keys]
    def transform(P,R,s):
        def items(h):
            return tuple(i for i,v in enumerate(h) for _ in range(v))
        A_rows = np.array([items(h) for h in (s_ph if s else ph)])
        @lru_cache(maxsize=256)
        def acol(i):
            x = np.zeros(len(A_rows),dtype=np.int64)
            for u in set(permutations(items(ph[i]))):
                c = np.ones_like(x)
                for j,v in enumerate(u):
                    c *= P[A_rows[:,j],v]
                x += c
            return x
        B = np.array([[poly(R,h).get(t,0) for t in rh] for h in rh])
        # Kronecker transform with only the surviving variable columns.
        pi = np.arange(len(A_rows)*len(B))//len(B)
        ri = np.arange(len(A_rows)*len(B))%len(B)
        def col(c):
            x = acol(c//len(rh))[pi]*B[ri,c%len(rh)]
            if not s:
                x[c] -= Q
            return x
        return np.array([sum(col(c) for c in cc) for cc in cols]).T
    eq = transform(PF,F,False)
    sh = transform(PS,S,True)
    fixed = next(i for i,cc in enumerate(cols) if anchor in cc)
    print('types',len(cells),'x',len(rh),'histograms',len(ph),'cols',len(cols),
          'signed-zero quantities (types)',len(bad_a),len(bad_b),flush=True)
    return eq,sh,fixed,sorted(bad_b),cols


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--pairs',type=int,choices=(1,2,3,4),default=4)
    ap.add_argument('--make',action='store_true')
    ap.add_argument('--check',action='store_true')
    args = ap.parse_args()
    if (args.check or args.make) and args.pairs!=4:
        ap.error('the certificate uses all four opposite pairs')
    eq,sh,j,bad,cols = problem(args.pairs)
    extra = moment_rows(cols) if args.pairs==4 else []
    path = Path(__file__).with_name('primal.json.gz')
    if args.check:
        with gzip.open(path,'rt') as f:
            w = json.load(f)
        verify(eq,sh,j,bad,extra,w,cols)
    else:
        x = numerical(eq,sh,j,bad,extra)
        if args.make:
            assert args.pairs==4 and x is not None
            w = rationalize(np.vstack([eq,sh[bad]]),j,x)
            verify(eq,sh,j,bad,extra,w,cols)
            with gzip.open(path,'wt',encoding='ascii') as f:
                json.dump(w,f,separators=(',',':'))


def chart(E,fixed):
    """Scale each row then obtain a chart using rank-revealing QR; discovery only."""
    E = E[np.any(E,axis=1)]
    scale = np.maximum(1,np.linalg.norm(np.delete(E,fixed,axis=1),axis=1))
    D = E/scale[:,None]
    keep = [i for i in range(D.shape[1]) if i!=fixed]
    M = D[:,keep]
    qr,r,p = la.qr(M.T, pivoting=True,mode='economic')
    d=np.abs(np.diag(r))
    rank = np.count_nonzero(d>max(d)*1e-10)
    piv = p[:rank]
    rhs = la.solve_triangular(r[:rank,:rank].T,-D[piv,fixed],lower=True)
    a = np.zeros(E.shape[1]); a[fixed]=1; a[keep]=qr[:,:rank]@rhs
    N = np.zeros((len(a),len(keep)-rank)); N[keep]=qr[:,rank:]
    print('rank',rank,'dim',N.shape[1], 'resid',max(abs(D@a)),flush=True)
    if max(abs(D@a))>1.e-9:
        return None,None
    return a,N


def numerical(eq,sh,j,bad,extra):
    a,N = chart(np.vstack([eq,sh[bad]]),j)
    if a is None:
        return
    # Normalize projected inequalities so near-identically-zero ones are not
    # magnified into false separating rows.
    P = np.vstack([N, sh@N/Q,-N,-sh@N/Q])
    b0 = sh@a/Q
    v = np.r_[a,b0,1-a,1-b0]
    for label,row,rhs in extra:
        P = np.vstack([P,row@N/rhs])
        v = np.r_[v,row@a/rhs-1]
    l = np.linalg.norm(P,axis=1)
    fixed=l<1e-9
    print('constant rows',sum(fixed),'minimum',min(v[fixed]),flush=True)
    if min(v[fixed]) < -1e-9:
        return
    norms = np.maximum(l[~fixed],1)
    P = P[~fixed]/norms[:,None]; v = v[~fixed]/norms
    # Maximize a common lower bound, for rational reconstruction from slack.
    res = linprog(np.r_[np.zeros(N.shape[1]),-1.],A_ub=np.c_[-P,np.ones(len(v))],
                  b_ub=v*Q,bounds=(None,None),method='highs-ipm',
                  options={'threads':1,'primal_feasibility_tolerance':1e-9})
    print('interior margin',res.message, res.fun,flush=True)
    if res.success and res.fun < -1e-8:
        return a+N@res.x[:-1]/Q


def moment_rows(cols):
    """Cauchy for the real part of <T²> and the imaginary part of <T>."""
    back = {v:k for k,cc in enumerate(cols) for v in cc}
    out = []
    cells,pair,*_ = classes()
    def hist_idx(ps):
        return histogram(ps,len(cells))
    for k in (2,1):
        # A half word has xor G on the four-cycle for T; for T² each of
        # its opposite pairs has xor G. Each expansion coefficient has
        # constant modulus by the trace identity for a permutation cycle.
        if k==1:
            half = [(a,b,c,a^b^c^G) for a,b,c in product(range(16),repeat=3)]
        else:
            half = [(a,b,a^G,b^G) for a,b in product(range(16),repeat=2)]
        from collections import Counter
        halfbins=Counter()
        for w in half:
            h=tuple(sorted((pair[w[0],w[2]],pair[w[1],w[3]])))
            halfbins[h,sum(trans(a) for a in w)%2]+=1
        lookup={h:i for i,h in enumerate(histograms(4,len(cells)))}
        counts=np.zeros(len(cols),dtype=np.int64)
        for (u,s),mu in halfbins.items():
            for (v,t),mv in halfbins.items():
                if s^t != k%2:
                    continue
                col=back.get(lookup[hist_idx(u+v)])
                if col is not None:
                    counts[col]+=mu*mv
        m=int(sum(counts))
        total=len(half)**2
        print(f'T^{k}: active real/imaginary coefficients {m} of {total}',flush=True)
        out.append((f'T^{k}',counts*m,total))
    return out


def rationalize(E,j,x):
    """Pick a nonsingular minor with QR; solve on a rational grid in FLINT."""
    from flint import fmpz_mat
    E=E[np.any(E,axis=1)]
    keep=np.delete(np.arange(E.shape[1]),j)
    D=E[:,keep].astype(float)
    D/=np.maximum(1,la.norm(D,axis=1))[:,None]
    _,r,row=la.qr(D.T,mode='economic',pivoting=True)
    dg=np.abs(np.diag(r)); rank=sum(dg>max(dg)*1e-10)
    rows=row[:rank]
    _,_,p=la.qr(D[rows],mode='economic',pivoting=True)
    piv=keep[p[:rank]]
    free=keep[p[rank:]]
    grid=10**11
    X=[0]*len(x)
    X[j]=grid
    for i in free:
        X[i]=round(x[i]*grid)
    t=E[rows]
    A=fmpz_mat(t[:,piv].tolist())
    rhs=fmpz_mat(t.tolist())*fmpz_mat(len(x),1,[-int(v) for v in X])
    sol,den=A.solve(rhs).numer_denom()
    den=int(den)
    Y=[int(v)*den for v in X]
    for i,z in zip(piv,sol.entries()):
        Y[i]=int(z)
    print('rational lift: denominator digits',len(str(grid*den)),flush=True)
    return {'d':str(grid*den),'n':list(map(str,Y))}


def verify(eq,sh,j,bad,extra,w,cols):
    from flint import fmpz_mat
    d=int(w['d']); x=list(map(int,w['n']))
    assert len(x)==eq.shape[1] and d>0 and x[j]==d and all(0<=v<=d for v in x)
    col=fmpz_mat(len(x),1,x)
    def apply(A):
        return [int(e) for start in range(0,len(A),64)
                for e in (fmpz_mat(A[start:start+64].tolist())*col).entries()]
    assert not any(apply(eq))
    b=apply(sh)
    assert all(0<=v<=Q*d for v in b) and all(b[i]==0 for i in bad)
    for label,row,rhs in extra:
        left=sum(int(u)*v for u,v in zip(row,x)); right=int(rhs)*d
        assert left>=right
        print(label,'Cauchy ratio floor to 1/10000:',(10000*left//right),'/ 10000')
    from coset_checks import all_cauchy
    _,pair,bs,_,_=classes()
    full=[0]*len(eq)
    for v,cc in zip(x,cols):
        for i in cc: full[i]=v
    assert 33*max(v for i,v in enumerate(x) if i!=j) <= d
    print('non-anchor ordinary and shadow maxima, per 10000 (floors):',
          10000*max(v for i,v in enumerate(x) if i!=j)//d,10000*max(b)//(Q*d))
    all_cauchy(full,pair,'ordinary',True)
    all_cauchy(b,bs,'bilinear',False)
    print('PASS exact signed ordinary and bilinear zeros, individual MacWilliams and shadows, moment cuts',flush=True)


if __name__ == '__main__':
    main()
