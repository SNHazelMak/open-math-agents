"""Rank-four R, central T_M, fixed |D:E|=2. Search complement-bit lifts."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys
from planes import lin, span, overlap_basis, words, save, Profile


def actions():
    for f,s in ((4,1),(4,3),(1,4),(3,4)):
        for q,d in product(range(1,16),repeat=2):
            if q==d or q>8 or (q<8 and d>8):
                continue
            for t in range(16):
                if q<8 and d<8 and t>8:
                    continue
                for b3,a in ((0,d),(d,0),(d,d)):
                    p = ((q,q,b3,a,0),(1,0,0,0,0),(0,2,0,0,0),(0,0,f,s,0),(1,2,t,0,3))
                    if len(span([16]+sum(overlap_basis(p,4,False),[])))>=16:
                        yield p


def cheap(p):
    l,m,n,c,x,y,r,s,v=p[5:]
    if c&7 or len(span([16,x,y,v]))<8:
        return False
    if len(span([16,x,y,v,l,m,n,r,s]))<16:
        return False
    if len(span([16,v,n]))>4:
        return False
    sq=lambda a:lin(p[0],a)
    msq = len(span([sq(x),sq(y)]))
    if msq!=len(span([sq(v)])):
        return False
    if len({len(span([sq(v),sq(a),sq(b)])) for a,b in ((x,r),(y,s),(x^y,r^s))})>1:
        return False
    return True


def complement(p):
    # Modulo [M,E], bit 3 is an extra central direction.
    q,d,t=p[0][0]&8,(p[0][2]|p[0][3])&8,p[4][2]&8
    l,m,n,c,x,y,r,s,v=p[5:]
    for vi,wi,ei in product((0,8),repeat=3):
        V,N=v|vi,n|wi
        F=span([V,16,t])
        FN=span([V,16,t,q,d,N,ei])
        if len(FN)>8:
            continue
        for xi,yi in product((0,8),repeat=2):
            X,Y=x|xi,y|yi
            if len(span(list(FN)+[X,Y]))!=len(FN)*4:
                continue
            for ci in (0,8):
                C=c|ci
                if len(span([C,X,Y]))!=len(F):
                    continue
                for li,mi in product((0,8),repeat=2):
                    L,M=l|li,m|mi
                    if len(span([L,M,N,C,X,Y,q,d]))!=len(FN)*2:
                        continue
                    for ri,si in product((0,8),repeat=2):
                        R,S=r|ri,s|si
                        if len(span(list(FN)+[X,Y,L,M,R,S]))!=32:
                            continue
                        data=[(X,L,R),(Y,M,S),(X^Y,L^M^C,R^S)]
                        g=[(len(span(list(F)+[a,b])),len(span(list(FN)+[a,h,b])))
                           for a,h,b in data]
                        if len(set(g))==1:
                            yield (L,M,N,C,X,Y,R,S,V,ei)


def second_centres(p):
    # Modulo Z(M)=R<u>, all layer elements centralize M. In N a
    # t-odd element moves a by u. The e-coordinate is free, and an
    # x-component requires cancelling [x,t] by u modulo R<w>.
    _,_,_,c,x,y,_,_,v=p[5:]
    m=sum(not ((lin((0,c,x),i)|lin((c,0,y),i)|lin((x,y,0),i))&7)
          for i in range(8))
    n=2 if v in span([16,19]) else 1
    return 512*m,512*n


def build(i, p, tr, vt):
    # The complement coordinate lies in the centre, not at slot a.
    save(i,p,tr,shift=0,centre=4)
    dest=Path(f"cand_{i}.g")
    body=dest.read_text().split("\n",1)[1]
    body=body.replace("g[1]*g[2]*g[3],g[4]","g[3],g[4]")
    body=body.replace("g{[1..3]}", "[g[1],g[2],g[1]*g[2]*g[4]]")
    for j,v in enumerate(vt,1):
        if v:
            assert v==8
            line=next(s for s in body.splitlines() if f"SetConjugate(c,4,{j}," in s)
            body=body.replace(line,line[:-2]+"*a[14]);")
    obj=Profile(p,4)
    m=list(range(8))
    n=[x+8*j for x in (0,4) for j in range(4)]
    gs=[n+[x^i for x in n] for i in (1,2,3)]
    roots=[int((obj.orders(h,tr)==2).sum())*16 for h in [m,n]+gs]
    dest.write_text(f"# O6 complement lift. Marked roots including 1: {roots}.\n"+body,encoding="ascii")
    print(i,roots)


if __name__=="__main__" and "--build" in sys.argv:
    p=((1,1,0,2,0),(1,0,0,0,0),(0,2,0,0,0),(0,0,3,4,0),(1,2,0,0,3),
       0,20,18,0,0,6,17,18,2)
    build(7,p,(0,4,0,8,8,0,1),(0,8,0))
elif __name__=="__main__":
    tally=Counter()
    examples={}
    for rows in actions():
        for p in words(rows,4,False):
            if not cheap(p):
                continue
            tally["cheap"]+=1
            ex=next(complement(p),None)
            if ex:
                key=(p[3][2:4],p[0],p[4][2])
                tally["lifted"]+=1
                tally[second_centres(p)]+=1
                examples.setdefault(key,ex)
    print(tally,len(examples))
    print(*list(examples.items())[:10],sep="\n")
