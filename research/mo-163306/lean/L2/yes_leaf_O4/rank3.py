"""Strict core R of rank three. Solve the six lift relations before powers."""
from itertools import product
from module import span, operator


def solve(rows):
    piv = {}
    for x,y in rows:
        while x:
            j=x.bit_length()-1
            if j not in piv:
                piv[j]=x,y
                break
            a,b=piv[j]
            x,y=x^a,y^b
        if not x and y:
            return
    for values in product(range(8),repeat=4-len(piv)):
        sol=[0]*4
        free=iter(values)
        for i in range(4):
            if i in piv:
                x,v=piv[i]
                for j in range(i):
                    if x>>j&1:
                        v ^= sol[j]
                sol[i]=v
            else:
                sol[i]=next(free)
        yield sol


def pencils(tc,wx,wy,extra):
    t=operator(tc)
    a,beta,p,q = [(extra>>i)&1 for i in range(4)]
    for fx,gx in product(range(16),repeat=2):
        if t[fx]!=a*wx or t[gx]!=0:
            continue
        for fy,gy in product(range(16),repeat=2):
            dp=t[fy] ^ (a*wy)
            ep=t[gy]
            eq=[]
            for u,v,w in [(fx,gx,wx),(fy,gy,wy)]:
                eq.extend([(u>>2, p*w ^ ((u>>1)&1)*dp),
                           (v&12, q*w ^ ((v>>1)&1)*ep),
                           ((u&12) ^ (v>>2), beta*w ^ ((u>>1)&1)*ep ^ ((v>>1)&1)*dp)])
            for dq,dr,eq0,er in solve(eq):
                d=operator((0,dp,dq,dr))
                e=operator((0,ep,eq0,er))
                if any(not d[i] and not e[i] for i in range(2,16,2)):
                    continue
                if len(span(d+e))!=8:
                    continue
                if min(len(set(d)),len(set(e)),len(set(x^y for x,y in zip(d,e))))<4:
                    continue
                yield d,e,[fx,fy,gx,gy]


def off_axis(tc,wx,wy,extra):
    # Both [x,t]=p and [y,t]=q independent of u in I/R.
    t=operator(tc)
    a,beta,p,q = [(extra>>i)&1 for i in range(4)]
    partial={(x,y):operator((0,x,y,0)) for x,y in product(range(8),repeat=2)}
    for fx,fy,gx,gy in product(range(16),repeat=4):
        dd=partial[t[fx]^a*wx,t[fy]^a*wy]
        ee=partial[t[gx],t[gy]]
        if (not dd[2] and not ee[2]) or (not dd[4] and not ee[4]) or (not dd[6] and not ee[6]):
            continue
        eq=[]
        for i,j,k in [(fx,gx,wx),(fy,gy,wy)]:
            eq.extend([(i>>3,p*k^dd[i]),((j>>3)*2,q*k^ee[j]),
                       ((i>>3)*2+(j>>3),beta*k^dd[j]^ee[i])])
        for dr,er,_,_ in solve(eq+[(4,0),(8,0)]):
            d=operator((0,dd[2],dd[4],dr))
            e=operator((0,ee[2],ee[4],er))
            if any(not d[i] and not e[i] for i in range(8,16,2)):
                continue
            if len(span(d+e))!=8:
                continue
            if min(len(set(d)),len(set(e)),len(set(x^y for x,y in zip(d,e))))<4:
                continue
            yield d,e,[fx,fy,gx,gy]


def rows(tc,wx,wy,extra,independent=False):
    t=operator(tc)
    a,beta,p,q = [(extra>>i)&1 for i in range(4)]
    choose=off_axis if independent else pencils
    x,y=(2,4) if independent else (1,2)
    for d,e,f in choose(tc,wx,wy,extra):
        for s in [i for i in range(16) if not d[i]]:
            for h in [i for i in range(16) if not e[i]]:
                for z in [i for i in range(16) if d[i]==e[s] and e[i]==d[h]]:
                    zz,ss,hh=z+16*beta,s+16*p,h+16*q
                    m=span(f+[zz])
                    pm=span(m|{ss,hh})
                    for b in [i for i in range(16) if d[i]==t[s]]:
                        for c in [i for i in range(16) if e[i]==t[h] and d[i]==e[b]^t[z]]:
                            if any(not t[i] and d[i]==t[b] and e[i]==t[c] for i in range(16)):
                                continue
                            bb=b+16*a
                            n=span([bb,c,zz])
                            pn=span(n|{ss,hh})
                            if len(span(pm|pn|{x,y}))!=32:
                                continue
                            line=[(x,f[0],f[2]),(y,f[1],f[3]),(x^y,f[0]^f[1],f[2]^f[3])]
                            if any(i in pn and j in pn for k,i,j in line):
                                continue
                            ab=tuple(len(span(n|set(col))) for col in line)
                            ph=tuple(len(span(pn|set(col))) for col in line)
                            yield (len(m),len(n),len(pm),2*len(pn),ab,ph),[
                                d[2],d[4],d[8],e[2],e[4],e[8],*f,bb,c,zz,ss,hh,*tc,wx,wy,x,y]


if __name__=='__main__':
    from collections import Counter
    for tc,wx,wy in [((1,2,4,0),2,3),((1,2,4,0),2,4),((1,2,0,0),2,4),((1,2,4,0),4,1)]:
        ct=Counter()
        reps={}
        for extra in [2,3,5,7,9,13,15]:
            for k,r in rows(tc,wx,wy,extra):
                m,n,pm,pn,a,b=k
                score=(m==n,pm==pn,len(set(a))==1,len(set(b))==1)
                ct[score]+=1
                reps.setdefault(score,(k,r))
        print(tc,wx,wy,ct,flush=True)
        for key in sorted(ct,reverse=True)[:2]:
            print(key,reps[key],flush=True)
