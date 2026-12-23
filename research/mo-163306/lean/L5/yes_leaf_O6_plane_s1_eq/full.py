"""Full-projection q=8: g1,g2,g3,x,t with y=g1*g2*g3 in D."""
from even import pc, span, lin, product, Counter, Path, Random
import sys


def tight(d,ss):
    vals = [tuple(lin(r,x) for r in d) for x in range(64)]
    fixes = [sum(1<<x for x in range(64) if not lin(vals[x],i) and not(i&16 and x&4))
             for i in range(64)]
    hits = []
    for group in ss:
        common = fixes[0]
        for u in group:
            common &= fixes[u]
        weight = len(group)*common.bit_count()
        if weight>64:
            return False
        if weight==64:
            hits.append(group)
    def join(allowed):
        return set().union(*(s for s in hits if s<=allowed))
    targets = [([1,2,4,8],[1,2,4]),([7,8,16,32],[8,16,32]),([7,8],[])]
    targets += [([7,8,16,32,u],[8,16,32,u]) for u in (1,2,4)]
    return all(join(span(allowed))==span(goal) for allowed,goal in targets)


def action(f,s,k,z):
    return ((1,0,0,0,0,0),(0,2,0,0,0,0),(0,0,0,0,3,0),
            (0,0,f,s,0,0),(0,0,0,k,0,z),(0,0,z,0,0,0))


def profile(q,d,row):
    s,c,v=row[:4],row[4:10],row[10:]
    y = lin(s,7)^c[0]^c[1]^c[3]
    cx = c[2]^c[4]^c[5]
    n=[32,cx,lin(v,7),v[3]]
    fn=n+[y,s[3]]
    def stat(der,extra,e):
        return len(span(der)),len(span(der+extra))<<e,len(span(lin(q,a) for a in der))
    if len(span([32]+row))<64:
        return None
    m0 = stat(c,s,0)
    n0 = stat(n,[y,s[3]],1)
    if m0[:2]!=n0[:2] or n0[0]<4 or n0[1]>32:
        return None
    gs=[]
    for i,(u,w) in enumerate([(c[0]^c[1],c[2]),(c[0]^c[3],c[4]),(c[1]^c[3],c[5])]):
        if len(span(fn+[u,w]))==len(span(fn)):
            return None
        gs.append(stat(n+[u,w,v[i]],[y,s[3],s[i]],1))
    if len({x[:2] for x in gs})>1:
        return None
    return m0,n0,gs


def roots(q,d,row,tr=(0,)*11):
    out=[]
    for x in range(16):
        layer=z=0
        for i in range(4):
            if not x>>i&1:
                continue
            z ^= lin(d[i],layer)
            for j in list(range(i+1,4))+[i]:
                if not x>>j&1:
                    continue
                r=i if i==j else 4+pc.pairs.index((i,j))
                tail=row[r]
                z^=tr[r]^lin(q,layer&tail)
                for k in range(j+1,4):
                    if x>>k&1:
                        z^=lin(d[k],tail)
                layer^=tail
        for e in (0,1):
            v=lin(row[10:],x) if e else 0
            zz=z^lin(d[4],v)^lin(q,v)^(tr[10] if e else 0)
            mask=x|(e<<5)
            norm=span(j^lin(col,mask) for j,col in zip(q,zip(*d)))
            out.append(256//len(norm) if layer==((v&4)<<3) and zz in norm else 0)
    m=sum(out[::2])
    counts=[sum(out[x] for x in range(32) if (x>>1)&7 in (i,i^7)) for i in (0,1,2,4)]
    hm=sum(out[:16:2])
    hn=sum(out[x] for x in range(32) if not x&14)
    return [m,counts[0]]+[v+counts[0] for v in counts[1:]],(hm,hn)


def build(i,args,q,row,tr=(0,)*11):
    d=action(*args)
    pc.tight=tight
    pc.build(i,q,d,row,tr)
    path=Path(f"cand_{i}.g")
    body=path.read_text().split("\n",1)[1]
    body=body.replace("g1,g2,x,y,t,e,a,b1,b2,b,r,u","g1,g2,g3,x,t,e,a,b1,b2,b,b3,u")
    body=body.replace("g{[3..5]}","[g[1]*g[2]*g[3],g[4],g[5]]")
    body=body.replace("[g[1],g[2],g[1]*g[2]*g[5]]","g{[1..3]}")
    path.write_text(f"# E4c, marked roots including 1: {roots(q,d,row,tr)[0]}.\n"+body, encoding="ascii")


def find(n):
    rng=Random(163306)
    tally=Counter()
    best={}
    ss=list(pc.subgroups())
    for i in range(n):
        args=(*rng.sample([1,2,3],2),rng.randrange(4),rng.randrange(1,4))
        d=action(*args)
        if not tight(d,ss):
            continue
        a,b,c,e=(rng.randrange(4) for _ in range(4))
        if len(span([a,b]))!=len(span([c,e])):
            continue
        q=(a,b,c,e,a^b,0)
        base=list(pc.basis(q,d))
        tally["models"]+=1
        for _ in range(3000):
            row=[0]*14
            for col in rng.sample(base,rng.randrange(1,len(base)+1)):
                row=[x^y for x,y in zip(row,col)]
            p=profile(q,d,row)
            if not p:
                continue
            tally["profiles"]+=1
            rt,tops=roots(q,d,row)
            if len(set(rt[2:]))>1 or rt[2]==rt[1]:
                continue
            tally["equal"]+=1
            key=(p[0]==p[1],len(set(p[2]))==1)
            cost=2*(rt[0]!=rt[1])+(tops[0]!=tops[1])
            if cost<best.get(key,4):
                print(key,cost,rt,tops,args,q,row,p,flush=True)
                best[key]=cost
    print(tally)


if __name__=="__main__":
    if "--build" in sys.argv:
        build(6,(3,1,2,1),(3,2,2,3,1,0),[26,0,1,1,2,17,41,0,0,0,36,0,32,0])
        build(7,(3,2,3,1),(3,2,2,3,1,0),[18,1,0,49,59,50,3,9,32,50,3,60,61,36])
    else:
        find(int(sys.argv[1]))
