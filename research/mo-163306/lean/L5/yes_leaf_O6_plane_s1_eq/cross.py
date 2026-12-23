"""Two shears, [t,y]=x modulo E. Solve pc overlaps first mod R, then in R."""
from itertools import product, combinations_with_replacement
from random import Random
from collections import Counter
from functools import lru_cache
from even import lin, span, Path

# pc order g1,g2,y,t,x,e, then b1,b2,a,b,r,u,z1,z2
pairs = [(j,i) for j in range(6) for i in range(j+1)]
words = [tuple(reversed(w)) for w in combinations_with_replacement(range(6),3)]


def collect(w, last=False):
    tails = []
    while True:
        opts = [j for j in range(len(w)-1) if w[j]>=w[j+1]]
        if not opts:
            return w,tails
        i = opts[-1 if last else 0]
        last = False
        j,k = w[i:i+2]
        suffix = w[i+2:]
        if j==k:
            rel = (5,) if j==3 else ()
        elif (j,k)==(3,2):
            rel = (2,3,4)
        else:
            rel = (k,j)
        if (j,k)!=(3,3):
            tails.append((pairs.index((j,k)),suffix))
        w = w[:i]+rel+suffix


def vector(w):
    return sum(1<<j for j in w)


def letters(v):
    return tuple(j for j in range(6) if v>>j&1)


overlaps = [[collect(w,k)[1] for k in (False,True)] for w in words]
squares = [collect(letters(v)*2) for v in range(64)]


def actions(l=0,p=1,h=0,c=1):
    return ((64,0,0,0,0,0),(0,128,0,0,0,0),(128,128,h<<6,32^192,192,0),
            (l<<6,l<<6,8,c<<6,p<<6,192),(0,0,32,192,0,0),(0,0,c<<6,0,0,0))


class Model:
    def __init__(self,d,q):
        self.d,self.q = d,q
        self.sq = [lin(q,i)<<6 for i in range(64)]
        self.maps = [[v^lin(row,v) for v in range(64)] for row in d]
        self.tr = [[self.act(v,letters(u))^v for v in range(64)] for u in range(64)]
        self.norm = [set(t^s for t,s in zip(row,self.sq)) for row in self.tr]
        self.fix = [sum(1<<j for j,v in enumerate(row) if not v) for row in self.tr]

    def act(self,v,w):
        for i in w:
            v = self.maps[i][v&63]^(v&192)
        return v

    def eval(self,tails,row):
        z = 0
        for i,suf in tails:
            v = self.act(row[i],suf)
            z ^= v^self.sq[v&z&63]
        return z

    def errors(self,row,mask):
        return sum(((self.eval(a,row)^self.eval(b,row))&mask)<<(8*i)
                   for i,(a,b) in enumerate(overlaps))

    def roots(self,row):
        out = [0]*64
        for v,(w,tails) in enumerate(squares):
            if not w and self.eval(tails,row) in self.norm[v]:
                out[v] = 256//len(self.norm[v])
        counts = [sum(out[j::4]) for j in range(4)]
        return [sum(out[i] for i in range(64) if not i&40),counts[0]] + [
            n+counts[0] for n in counts[1:]], out

    def tight(self):
        expected = [span(x) for x in ([1,2],[16,32],[16,32,1],[16,32,2],[16,32,7],[0])]
        hits = [set() for _ in expected]
        for group in subgroups():
            common = self.fix[0]
            for v in group:
                common &= self.fix[v]
            weight = len(group)*common.bit_count()
            if weight>64:
                return False
            if weight==64:
                for j,(m,l) in enumerate(((40,[0]),(3,[0]),(3,[0,1]),(3,[0,2]),(3,[0,3]),(43,[0]))):
                    if all((u&m) in l for u in group):
                        hits[j].update(group)
        return hits==expected


@lru_cache(None)
def subgroups():
    seen = {frozenset({0})}
    cur = list(seen)
    while cur:
        v = cur.pop()
        for a in range(1,64):
            if a in v:
                continue
            u = span([*v,a])
            if a&8:
                u = span([*u,32])
            if any(bool(a&8)*bool(x&4)!=bool(x&8)*bool(a&4) for x in v):
                u = span([*u,16])
            u = frozenset(u)
            if u not in seen:
                seen.add(u)
                cur.append(u)
    return list(seen)


def reduce_col(pivots,v,col):
    while v:
        k = v.bit_length()
        if k not in pivots:
            break
        p,r = pivots[k]
        v ^= p
        col ^= r
    return v,col


def unpack(v):
    return [(v>>(8*i))&255 for i in range(21)]


def basis(model,bits):
    pivots,base = {},[]
    mask = sum(1<<j for j in bits)
    for i,j in product(range(21),bits):
        if pairs[i]==(3,3):
            continue
        col = 1<<(8*i+j)
        v,col = reduce_col(pivots,model.errors(unpack(col),mask),col)
        if v:
            pivots[v.bit_length()] = v,col
        else:
            base.append(col)
    return pivots,base


def lifts(model):
    _,base = basis(model,range(6))
    pivots,centre = basis(model,(6,7))
    for col in base:
        z = model.errors(unpack(col),192)
        z,col = reduce_col(pivots,z,col)
        if z:
            pivots[z.bit_length()] = z,col
        else:
            yield col
    yield from centre


def mix(base,rng):
    v = 0
    for col in base:
        if rng.randrange(2):
            v ^= col
    return v


def probe(n):
    rng = Random(163306)
    model = Model(actions(),(1,1,2,0,0,0))
    print("tight",model.tight(),len(subgroups()))
    base = list(lifts(model))
    print("dims",len(base))
    counts = Counter()
    for _ in range(n):
        v = mix(base,rng)
        bad = model.errors(unpack(v),255)
        counts[bad==0] += 1
        if not bad:
            row = unpack(v)
            assert not model.errors(row,255)
            rank = len(span([8,32,64,128]+row))
            counts[rank] += 1
            if rank>=128:
                print(row, model.roots(row)[0])
                break
    print(counts)


def profile(row):
    m = [32,64,128]+[row[i] for i in (1,3,4,10,11,12)]
    n = [8,32,64,128]+[row[i] for i in (12,13,14)]
    fn = n + [row[5],row[17],row[19],row[20]]
    v = [row[k] for k in (0,2,5,14)]
    p = len(span(m+fn+v+[row[6],row[7]]))
    if p<128:
        return None
    m0 = (len(span(m)),len(span(m+v)))
    n0 = (2*len(span(n)),4*len(span(fn)))
    gs = []
    faith = []
    for i in (1,2,3):
        a,b,c = [lin(row[j:j+2],i) for j in (3,6,10)]
        s = lin([row[0],row[2]],i)^(row[1] if i==3 else 0)
        gs.append((2*len(span(n+[a,b,c])),4*len(span(fn+[a,b,c,s]))))
        faith.append(len(span(fn+[a,c]))>len(span(fn)))
    return m0,n0,tuple(gs),sum(faith)


def tune(m,row):
    # For each coset of <x,e,E>, shift its square by a central vector.
    opts = {}
    for u in (0,16,32,48):
        for j in range(8):
            w,tails = squares[u+j]
            assert not w
            v = m.eval(tails,row)
            image = m.norm[u+j]
            opts[u+j] = [256//len(image) if (v^(z<<6)) in image else 0 for z in range(4)]
    for t4 in range(4):
        choices = []
        for j in range(8):
            cur = {}
            for z in range(4 if j else 1):
                left = opts[j][z]+opts[j+16][z]
                right = opts[j+32][z^t4]+opts[j+48][z^t4]
                cur.setdefault((left+right,left,opts[j][z]),[]).append(z)
            choices.append(cur)
        lines = []
        for i in range(4):
            line = {}
            for a,b in product(choices[i],choices[i+4]):
                t = a[0]+b[0]
                if i and not t:
                    continue
                for j,k in product(choices[i][a],choices[i+4][b]):
                    key = (a[1]+b[1],a[0] if i<3 else b[0],a[2],j^k)
                    line.setdefault(t,{})[key] = j,k
            lines.append(line)
        for t in set(lines[1])&set(lines[2])&set(lines[3]):
            for n in lines[0]:
                for a,b,c,d in product(lines[0][n],*(line[t] for line in lines[1:])):
                    if a[3]^b[3]^c[3]^d[3]:
                        continue
                    ms = sum(r[0] for r in (a,b,c,d))
                    hm = sum(r[2] for r in (a,b,c,d))
                    tops = (b[1],c[1],d[1])
                    cost = 4*(ms!=n)+2*(hm!=a[1])+(len(set(tops))-1)
                    zs = [lines[0][n][a],lines[1][t][b],lines[2][t][c],lines[3][t][d]]
                    result = row.copy()
                    for i,z in zip((0,2,5,1,3,4,20),(
                            zs[1][0],zs[2][0],zs[0][1],zs[1][0]^zs[2][0]^zs[3][0],
                            zs[1][0]^zs[0][1]^zs[1][1],zs[2][0]^zs[0][1]^zs[2][1],t4)):
                        result[i] ^= z<<6
                    yield cost,result,(ms,n,t,hm,a[1],tops)


def search(n):
    rng = Random(163306)
    tally = Counter()
    best = {}
    for modelnum in range(n):
        a = (rng.randrange(4),rng.choice([1,2]),rng.randrange(4),rng.randrange(1,4))
        Q,J = rng.choice([(0,0),(1,2),(2,1),(3,1),(3,2),(1,3),(2,3)])
        q = (Q,Q,J,rng.choice([0,J]),0,0)
        if q[3]:
            continue  # t moves a by b, so b must be an involution.
        m = Model(actions(*a),q)
        base = list(lifts(m))
        for _ in range(300):
            row = unpack(mix(base,rng))
            if m.errors(row,255):
                continue
            prof = profile(row)
            if not prof:
                continue
            m0,n0,gs,f = prof
            tally[(m0==n0,len(set(gs))==1,f==3)] += 1
            if len(set(gs))>1 or gs[0][0]<=n0[0]:
                continue
            for cost,r,counts in tune(m,row):
                key = (bool(Q),m0==n0,f==3)
                if cost>=best.get(key,10):
                    continue
                best[key] = cost
                assert not m.errors(r,255)
                print(key,cost,a,q,prof,counts,r,flush=True)
                break
    print(tally)


def build(i,a,q,row):
    m = Model(actions(*a),q)
    assert m.tight() and not m.errors(row,255)
    roots = m.roots(row)[0]
    assert len(set(roots[2:]))==1 and roots[2]>roots[1]
    lines = []
    def power(k,word):
        if word:
            lines.append(f"  SetPower(c,{k},{'*'.join(word)});")
    def conj(k,l,word):
        if word:
            lines.append(f"  SetConjugate(c,{k},{l},a[{k}]*{'*'.join(word)});")
    def tail(v):
        return [f"a[{j+7}]" for j in range(8) if v>>j&1]
    for (k,l),v in zip(pairs,row):
        if k==l:
            power(k+1,["a[6]"] if k==3 else tail(v))
        else:
            conj(k+1,l+1,(["a[5]"] if (k,l)==(3,2) else [])+tail(v))
    for j in range(6):
        power(j+7,tail(q[j]<<6))
        for k in range(6):
            conj(j+7,k+1,tail(m.d[k][j]))
    name = f"cand_{i}"
    Path(name+".g").write_text(f"""# Crossed shears. Roots including identity: {roots}.
# Pc order: g1,g2,y,t,x,e,b1,b2,a,b,r,u,z1,z2.
{name}Mark := function()
  local a,c,p,g,u,m,n;
  a:=GeneratorsOfGroup(FreeGroup(14));
  c:=SingleCollector(a,2);
{chr(10).join(lines)}
  p:=GroupByRws(c);
  g:=Pcgs(p);
  u:=g{{[7..14]}};
  m:=Subgroup(p,Concatenation(u,g{{[1,2,3,5]}}));
  n:=Subgroup(p,Concatenation(u,g{{[3..6]}}));
  return [p,m,n,[g[1],g[2],g[1]*g[2]*g[3]]];
end;
Candidate := function() return {name}Mark()[1]; end;
""",encoding="ascii")


if __name__ == "__main__":
    import sys
    if "--build" in sys.argv:
        build(3,(1,2,3,3),(0,)*6,[128,240,192,210,33,163,208,17,241,0,64,192,192,192,64,128,192,128,0,0,128])
    else:
        search(int(sys.argv[1])) if len(sys.argv)>1 else probe(5000)
