"""Cheap class-three marking tests, before constructing a pc group.

Quotient by the common elementary abelian base <I,w> (+v outside M).
Order: d,e,t,x,y. All base actions have image in R. Work modulo R
for the two-step commutator and square forms.
"""
from functools import reduce
from operator import xor
from module import span, operator
from plane import D,E,dot,data
from rank3 import rows


def profile(row,orbit=False,lines=False,twists=None):
    if len(row) == 12:
        mask,x,y,f,j,g,k,b,c,z,s,h=row
        r=2;w=32
        d,e=[D(i) for i in range(w)],[E(i) for i in range(w)]
        t=[(i&1)+2*dot(mask,i>>1) for i in range(w)]
        wx,wy=2,3
    else:
        d,e=operator((0,*row[:3])),operator((0,*row[3:6]))
        f,j,g,k,b,c,z,s,h=row[6:15]
        x,y=row[21:23] if len(row)>21 else (1,2)
        r=3;w=16
        t=operator(row[15:19])
        wx,wy=row[19:21]
    v=w*2
    pairs={(0,1):z,(0,2):b,(1,2):c,(0,3):f,(1,3):g,(0,4):j,
           (1,4):k,(2,3):x,(2,4):y}
    powers=[s,h,v,0,0]
    acts=[d+[0,t[b%w]],e+[0,t[c%w]],t+[0,0],[0]*w+[wx,t[x]],[0]*w+[wy,t[y]]]
    def act(q,a):
        return reduce(xor,(acts[i][a%w]^(acts[i][-2] if a&w else 0)
                           ^(acts[i][-1] if a&v else 0)
                           for i in range(5) if q>>i&1),0)
    def square(q):
        return reduce(xor,(powers[i] for i in range(5) if q>>i&1),0)^reduce(
            xor,(a for (i,j),a in pairs.items() if (q>>i)&(q>>j)&1),0)
    sq=[square(q) for q in range(32)]
    def comm(i,j):
        return sq[i]^sq[j]^sq[i^j]
    if orbit:
        return [tuple(sorted(len(span([act(q,i) for q in [1,2,4,xq]]))
                             for i in range(v*2))) for xq in [8,16,24]]
    if lines:
        # For the mask-one plane actions, every exterior coset has
        # [q,K_N]=R. Its class size and square counts then depend only
        # on the square and commutator forms modulo R.
        def hist(xq):
            qs=[1,2,4,xq]
            return tuple(sorted((len(span(comm(q,p) for p in qs)),not sq[q])
                                for q in span(qs) if q))
        return [hist(xq) for xq in [8,16,24]]
    def group(qs,is_m):
        group=span(qs)
        base=v if is_m else 2*v
        derived=span([comm(a,b) for a in qs for b in qs])
        central=1 if is_m else (w if len(qs)==3 else 0)
        gamma=len(span([act(i,b) for i in qs for b in derived]))
        second=base*sum(all(comm(a,b) in (0,central) for b in qs) for a in group)
        centralizer=[a for a in group if all(not act(a,b) for b in derived)]
        omega=base*len(span(a for a in group if not sq[a]))
        # Compare size and rank of Frattini of the derived centralizer.
        cbasis=[1<<i for i in range((base-1).bit_length())]
        cphi=len(span([act(a,b) for a in centralizer for b in cbasis]))
        if twists is not None:
            def power(a):
                return (twists[0] if a&8 else 0)^(twists[1] if a&16 else 0)
            def killed(a):
                return not sq[a] and power(a) in span(act(a,b) for b in cbasis)
            omega=base*len(span(a for a in group if killed(a)))
            ca=span(act(a,b) for a in centralizer for b in cbasis)
            cq=span(comm(a,b) for a in centralizer for b in centralizer)
            cphi=(len(ca)*len(cq),len(span(list(cq)+[sq[a] for a in centralizer]))*
                  len(span(list(ca)+[power(a) for a in centralizer])))
        return gamma,second,(len(centralizer)*base,cphi),omega
    return [group([1,2,8,16],True),group([1,2,4],False)]+[
        group([1,2,4,i],False) for i in [8,16,24]]


def check(source):
    from collections import Counter
    ct=Counter()
    reps={}
    for k,row in source:
        m,n,pm,pn,ab,ph=k
        if m!=n or pm!=pn or len(set(ab))!=1 or len(set(ph))!=1:
            continue
        p=profile(row)
        mismatches=tuple(i for i in range(4) if p[0][i]!=p[1][i])
        line=tuple(i for i in range(4) if len({x[i] for x in p[2:]})>1)
        key=(len(mismatches)+len(line),mismatches,line)
        ct[key]+=1;reps.setdefault(key,(p,row))
    for k in sorted(ct)[:3]:
        print(k,ct[k],reps[k],flush=True)


if __name__=='__main__':
    for extra in [9,2,5,14]:
        print('plane',extra,flush=True)
        check(data(1,extra))
    for wx,wy in [(2,4),(4,1),(4,3),(4,2),(3,4)]:
        print('rank3',wx,wy,flush=True)
        check(p for extra in [2,3,4,5,6,7,9,13,15] for p in rows((1,2,0,0),wx,wy,extra))
