"""Verify the stored feasibility certificate with Python integers; no solver imports."""
import gzip
import json
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import comb, prod
from pathlib import Path

from coset_checks import all_cauchy


def bracket(a,b):
    return ((a & (b>>2)).bit_count()+((a>>2) & b).bit_count())%2


def q(a):
    return (a&(a>>2)).bit_count()%2


def pauli_cells():
    # Enumerate basis images of all symplectic maps fixing the high Z (4).
    group=[]
    for a,b,c in product(range(1,16), repeat=3):
        B=[a,b,4,c]
        if not all(bracket(x,y)==bracket(1<<i,1<<j)
                   for i,x in enumerate(B) for j,y in enumerate(B)):
            continue
        image=[]
        for u in range(16):
            v=0
            for i,z in enumerate(B):
                if u>>i&1: v^=z
            image.append(v)
        assert len(set(image))==16
        group.append(image)
    assert len(group)==48
    table={}
    cells=[]
    for a,b in product(range(16), repeat=2):
        if (a,b) not in table:
            C={(g[x],g[y]) for g in group for x,y in [(a,b),(b,a)]}
            assert not C.intersection(table)
            for w in C: table[w]=len(cells)
            cells.append(C)
    frow={}; srow={}
    for a,b in table:
        frow[a,b]=tuple(sum((-1)**(bracket(a,u)^bracket(b,v)) for u,v in C)
                        for C in cells)
        srow[a,b]=tuple(sum((-1)**(bracket(a,u)^bracket(b,v)^q(u)^q(v)) for u,v in C)
                        for C in cells)
    F=[frow[min(C)] for C in cells]
    assert all(frow[w]==F[table[w]] for w in table)
    S=sorted(set(srow.values()))
    assert len(F)==len(S)==16
    shadow={w:S.index(srow[w]) for w in table}
    return cells,table,shadow,F,S


PAIRS=[(0,2),(4,6),(1,3),(5,7)]


def turn(w):
    return tuple(w[i] for i in [3,0,1,2,7,4,5,6])


def sign_checks():
    # In the i^l X^x Z^z presentation T-conjugation adds twice the parity
    # on the landing sites; right multiplication by Z^g keeps l unchanged.
    # Work in phases mod 4, including every power, not only the first two.
    for a,b,c,d in product(range(16),repeat=4):
        for h in (0,4):
            w=(a,b,a^h,b^h,c,d,c^h,d^h)
            y=lambda W:sum((v&(v>>2)).bit_count() for v in W)
            l=y(w)
            v=w; e=l; badA=badS=False
            for k in range(1,5):
                v=turn(v)
                e+=2*((v[0]^v[4])&1)
                for g in (0,4):
                    u=tuple(z^g for z in v)
                    if u!=w: continue
                    # Hermiticity of v and commutation with global g
                    # ensure an even difference from the canonical phase.
                    assert (e-y(u))%2==0
                    badA|=bool((e-y(u))%4)
                    badS|=bool((e+2*k-y(u))%4)
            yield w,badA,badS


def controls():
    # Invert the supported-purity sum for a partial trace: h_j is the
    # squared mass on one *specified* exact support of size j.
    for d in (2,3,4):
        purity=[Fraction(1,d**min(k,8-k)) for k in range(9)]
        h=[]
        for k in range(9):
            h.append(d**k*purity[k]-sum(comb(k,j)*h[j] for j in range(k)))
        A=[comb(8,j)*x for j,x in enumerate(h)]
        shadows=[]
        for j in range(9):
            shadows.append(comb(8,j)*sum((-1)**b*comb(j,a)*comb(8-j,b)*purity[a+b]
                                         for a in range(j+1) for b in range(9-j)))
        print(f'control (8,{d}): A_6={A[6]}, S_0={shadows[0]}')
        if d==2:
            assert h[6]==-3
        if d==3:
            assert shadows[0]==Fraction(-32,81)
        if d==4:
            assert A==[1,0,0,0,0,840,4620,21000,39075]
            assert shadows==[Fraction(v,128) for v in (3,0,2100,0,13650,0,15540,0,1475)]
            # Unsymmetrised per-label primal, not just weight-level positivity.
            a=[h[j]/15**j for j in range(9)]
            assert all(0<=v<=1 for v in a)
            def polynomial(rows):
                p=[1]
                for v in rows:
                    p=[(p[i] if i<len(p) else 0)+(v*p[i-1] if i else 0)
                       for i in range(len(p)+1)]
                return sum(t*s for t,s in zip(a,p))/4**8
            assert all(polynomial([15]*(8-j)+[-1]*j)==a[j] for j in range(9))
            # sum_v (-1)^[p,v]+q(v) = 4(-1)^q(p) locally.
            assert all(0<=polynomial([3]*(8-j)+[-5]*j)<=1 for j in range(9))


def genuine_lifts():
    lines={tuple(map(int,s)) for s in ('057','123','145','367','016','034','247','256')}
    pi=(4,3,6,7,2,1,0,5)
    inv=tuple(pi.index(i) for i in range(8))
    count=plus=minus=plain=0
    for p in permutations(range(8)):
        if {tuple(sorted(p[i] for i in line)) for line in lines}!=lines:
            continue
        count+=1
        for k,r in [(1,pi),(-1,inv)]:
            if not all(p[pi[i]]==r[p[i]] for i in range(8)):
                continue
            plus+=k==1; minus+=k==-1
            delta={p[0],p[1]}^({0,1} if k==1 else {inv[0],inv[1]})
            plain+=k==1 and not delta
            # A local product of D's corrects this mismatch on the edges.
            assert any({i for i in range(8) if mask>>i&1}^
                       {r[i] for i in range(8) if mask>>i&1}==delta for mask in range(256))
    assert count==48
    print('incidence automorphisms',count,'normalizing pi with exponents +1/-1:',
          plus,minus,'plain commuting with literal T:',plain)


def histogram_keys():
    return sorted({tuple(u.count(i) for i in range(16))
                   for u in product(range(16),repeat=4)})


def transform(v,K):
    # Apply each local 16x16 matrix on the ordered four-pair grid (not a
    # histogram polynomial/matrix). All values are Python arbitrary integers.
    n=16**4
    for j in range(4):
        step=16**j
        out=[0]*n
        for block in range(0,n,16*step):
            for k in range(step):
                start=block+k
                inp=v[start:start+16*step:step]
                for t,row in enumerate(K):
                    out[start+t*step]=sum(a*b for a,b in zip(row,inp))
        v=out
    return v


def subset_shadows(st,bs,den):
    rows=[Counter() for _ in range(4)]
    for (a,b),i in bs.items():
        rows[2*q(a)+q(b)][i]+=1
    # Contract in pair order, preserving each ordered site's swap sign.
    for k in range(4):
        size=16**(3-k)
        out=[]
        for b in range(4**k):
            for coeff in rows:
                parts=[st[(b*16+i)*size:(b*16+i+1)*size] for i in coeff]
                out.extend(sum(t*v for t,v in zip(coeff.values(),xs)) for xs in zip(*parts))
        st=out
    sums=[0]*9
    for mask,v in enumerate(st):
        anti=mask.bit_count()
        j=8-anti
        expected=sum((-1)**b*comb(j,a)*comb(anti,b)*Fraction(1,4**min(a+b,8-a-b))
                     for a in range(j+1) for b in range(anti+1))
        assert Fraction(256*v,65536**2*den)==expected
        sums[j]+=expected
    print('target subset shadows (all 256 patterns):',','.join(map(str,sums)))


def main():
    controls()
    genuine_lifts()
    cs,ids,bs,F,S=pauli_cells()
    hs=histogram_keys(); hix={h:i for i,h in enumerate(hs)}
    def key(w,tab):
        u=[tab[w[i],w[j]] for i,j in PAIRS]
        return hix[tuple(u.count(z) for z in range(16))]
    badA=set(); badS=set(); nA=nS=weightedA=weightedS=0
    for w,a,s in sign_checks():
        # 4/orbit size on these short physical orbits, including +g.
        mult=1+int(turn(w) in (w,tuple(z^4 for z in w)))
        if a: badA.add(key(w,ids)); nA+=1; weightedA+=mult
        if s: badS.add(key(w,bs)); nS+=1; weightedS+=mult
    def rep(h):
        digits=[min(C) for i,C in enumerate(cs) for _ in range(h[i])]
        th=[ids[u^4,v^4] for u,v in digits]
        th=tuple(th.count(i) for i in range(16))
        vals=sum((list(d) for d in digits),[])
        m=max(vals.count(0),vals.count(4))
        if (hix[h] in badA or hix[th] in badA or
                sum(a&1 for a in vals)%2 or 4<=m<8):
            return None
        return min(hix[h],hix[th])
    groups=[rep(h) for h in hs]
    keys=sorted(set(groups)-{None})
    w=json.loads(gzip.decompress(Path(__file__).with_name('primal.json.gz').read_bytes()))
    d=int(w['d']); x=list(map(int,w['n']))
    assert len(keys)==len(x)==1175 and d>0 and all(0<=v<=d for v in x)
    assign=dict(zip(keys,x)); assign[None]=0
    a=[assign[g] for g in groups]
    index=[hix[tuple(u.count(t) for t in range(16))] for u in product(range(16),repeat=4)]
    vals=[a[i] for i in index]
    assert transform(vals,F)==[65536*v for v in vals]
    st=transform(vals,S)
    b=[None]*len(hs)
    for i,v in zip(index,st):
        assert b[i] in (None,v)
        b[i]=v
    assert all(0<=v<=65536*d for v in b) and all(b[i]==0 for i in badS)
    assert not any(a[i] for i in badA) and a[key((0,)*8,ids)]==a[key((4,)*8,ids)]==d
    assert all(not b[key(tuple([v]*8),bs)] for v in (0,4))
    # Independent weight sums (ordinary) and normalization of the Bell shadow.
    weights=[0]*9
    for u,v in zip(product(range(16),repeat=4),vals):
        wt=sum(sum(t!=0 for t in min(cs[i])) for i in u)
        weights[wt]+=v*prod(len(cs[i]) for i in u)
    assert weights==[v*d for v in (1,0,0,0,0,840,4620,21000,39075)]
    size=Counter(bs.values())
    assert sum(v*prod(size[i] for i in u) for u,v in zip(product(range(16),repeat=4),st))==65536**2*d
    shadow_cells=[{w for w,i in bs.items() if i==k} for k in range(16)]
    props=[]
    for C in shadow_cells:
        p={(q(v)^q(w),bracket(v^w,4),bs[v^4,w^4]) for v,w in C}
        assert len(p)==1
        props.append(p.pop())
    for u,v in zip(product(range(16),repeat=4),st):
        if sum(props[i][0] for i in u)%2 or sum(props[i][1] for i in u)%2:
            assert v==0
        assert b[hix[tuple(sum(props[i][2]==k for i in u) for k in range(16))]]==v
    assert 33*max(v for v in x if v<d)<=d and 33*max(b)<=65536*d and x.count(d)==1
    print('signed collisions, ordinary/bilinear:',nA,nS,'(classes:',len(badA),len(badS),')')
    assert weightedA==weightedS==4*16512
    print('inconsistent signed orbits for each table:',weightedA//4)
    print('target: exact coordinatewise transforms, anchors, orbit zeros, AME weights, Bell normalization PASS')
    subset_shadows(st,bs,d)
    all_cauchy(a,ids,'ordinary',True)
    all_cauchy(b,bs,'bilinear',False)
    print('PASS')


if __name__=='__main__':
    main()
