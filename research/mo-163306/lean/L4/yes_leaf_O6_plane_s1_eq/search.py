"""Local pc search. Run from this directory with py search.py."""
from itertools import combinations, product
from collections import Counter
from pathlib import Path


def lin(row, v):
    r = 0
    while v:
        r ^= row[(v & -v).bit_length()-1]
        v &= v-1
    return r


def span(values):
    s = {0}
    for v in values:
        if v not in s:
            s |= {u ^ v for u in s}
    return s


PAIRS = [(0, 1), (0, 2), (1, 2)]
# Layer b1,b2,b3,d, followed by a,u; each row is a map to the centre.
# t also acts by a -> a+u. Top squares and commutators take values
# in the layer. c_12 denotes [g2,g1], v_1 denotes [t,g1].
SEED = ((0, 3, 3, 0, 1, 0), (1, 0, 0, 2, 0, 0),
        (0, 2, 0, 0, 0, 0), (0, 0, 3, 0, 0, 0), (0, 0, 0, 2, 0, 1),
        4, 1, 0, 11, 9, 0, 13, 8, 1)


def constraints(p):
    q, d1, d2, d3, t = p[:5]
    d = d1, d2, d3
    s, c, v = p[5:8], p[8:11], p[11:14]
    for i in range(3):
        yield lin(d[i], s[i])
        yield lin(d[i], v[i]) ^ lin(q, v[i]) ^ lin(t, s[i])
    for k, (i,j) in enumerate(PAIRS):
        yield lin(d[i], c[k]) ^ lin(q, c[k]) ^ lin(d[j], s[i])
        yield lin(d[j], c[k]) ^ lin(q, c[k]) ^ lin(d[i], s[j])
        yield lin(t, c[k]) ^ lin(d[j], v[i]) ^ lin(d[i], v[j])
    yield lin(d[0], c[2]) ^ lin(d[1], c[1]) ^ lin(d[2], c[0])


def masks(x):
    return [i for i in range(3) if (x>>i)&1] + [
        3+k for k,(i,j) in enumerate(PAIRS) if (x>>i)&(x>>j)&1]


MASKS = [sum(1 << i for i in masks(x)) for x in range(8)]


def roots(p, tails=(0,)*7, shift=2, centre=2):
    q, d1, d2, d3, t = p[:5]
    out = [0]*16
    for x in range(8):
        for e in range(2):
            v=lin(p[11:14],x)
            if lin(p[5:11], MASKS[x]) ^ (e*((v<<1)&(1<<(len(q)-1)))):
                continue
            norm = [u ^ lin((v,w,y), x) for u,v,w,y in zip(q,d1,d2,d3)]
            target = lin(tails, MASKS[x])
            if e:
                norm[-2] ^= t[-1]
                target ^= tails[6]
                for i, v in enumerate(p[11:14]):
                    if x>>i & 1:
                        target ^= lin(t,v) ^ lin(q,v)
            image = span(norm)
            if target in image:
                out[x + 8*e] = (1 << (len(q)+centre)) // len(image)
    m = sum(out[x + 8*((x&shift).bit_count()%2)] for x in range(8))
    n = sum(out[x] for x in (0,7,8,15))
    return (m,n,*(n+sum(out[z]+out[z+8] for z in (x,x^7)) for x in (1,2,4)))


def local():
    opts = []
    for j, row in enumerate(SEED[:5]):
        for i, u in enumerate(row):
            if i==5 and j!=4 or i==4 and j==4:
                continue
            opts.append([(j,i,v) for v in range(4) if v!=u and not (j==4 and i==5 and not v)])
    for j, u in enumerate(SEED[5:],5):
        opts.append([(j,None,v) for v in range(16) if v!=u])
    for r in (0,1,2):
        for items in combinations(opts, r):
            for values in product(*items):
                p = list(SEED)
                for j,i,v in values:
                    if i is None:
                        p[j] = v
                    else:
                        p[j] = p[j][:i]+(v,)+p[j][i+1:]
                if not any(constraints(p)):
                    yield tuple(p),values


def overlap_basis(rows,centre,allow_a=False):
    """Nullspace for s,c,v. The t-shear permits a only in v."""
    dim = len(rows[0])
    pivots = {}
    for i,j in product(range(9),range(dim)):
        if j==dim-2 and (i<6 or not allow_a):
            continue
        column = [0]*9
        column[i] = 1<<j
        w = sum(v<<(centre*k) for k,v in enumerate(constraints(rows+tuple(column))))
        while w:
            pivot = w.bit_length()-1
            if pivot not in pivots:
                pivots[pivot] = w,column
                break
            bit,vec = pivots[pivot]
            w ^= bit
            column = [u^v for u,v in zip(column,vec)]
        else:
            yield column


def words(rows,centre,allow_a=False):
    base=list(overlap_basis(rows,centre,allow_a))
    p=[0]*9
    for i in range(1<<len(base)):
        if i:
            p=[u^v for u,v in zip(p,base[(i&-i).bit_length()-1])]
        yield rows+tuple(p)


def plane(Q=1,A=4,T=1):
    return ((Q,Q,0,A,0),(1,0,0,0,0),(0,2,0,0,0),
            (0,0,3,4,0),(0,0,0,0,T))


def middle(Q=1,A=0,D=4,T=0):
    return ((Q,Q,D,A,0),(1,0,0,0,0),(0,2,0,0,0),
            (1,2,4,3,0),(1,2,T,0,3))


def screen(p):
    """Order of derived, Frattini; ranks of their squares, third term."""
    q,d1,d2,d3,t=p[:5]
    u=1<<(len(q)-1)
    if len(span([u,*p[5:]]))<u: return None
    c=p[8:11]
    v=p[11]^p[12]^p[13]
    y=lin(p[5:11],63)
    dn=[u,v]
    if len(span(c))!=len(span(dn)): return None
    cols=[a^b^r for a,b,r in zip(d1,d2,d3)]
    def profile(der,extra,acts,e):
        return (len(span(der)),len(span(der+extra))<<e,
                len(span(lin(q,x) for x in der)),len(span(lin(q,x) for x in der+extra)),
                len(span(lin(d,x) for d in acts for x in der)))
    res=[profile(list(c),list(p[5:8]),p[1:4],0),profile(dn,[y],[cols,t],1)]
    for i in range(3):
        res.append(profile(dn+[p[11+i],c[0]^c[1]^c[2]^c[2-i]],[y,p[5+i]],[cols,t,p[1+i]],1))
    return res


def score_delta(a,b):
    if a[0]!=b[0]:return 10
    return 4*(a[1]!=b[1])+(a[2]!=b[2])+(a[3]!=b[3])+(a[4]!=b[4])


def cost(res):
    if not res: return 1000
    return 3*score_delta(*res[:2])+sum(score_delta(res[i+2],res[j+2]) for i,j in PAIRS)


def save(index,p,tails=(0,)*7,shift=2,centre=2):
    assert not any(constraints(p))
    q, d1, d2, d3, t = p[:5]
    n = 5+len(q)+centre
    z = list(range(n-centre+1,n+1))
    b = list(range(8,z[0]))+[6,7]
    def word(inds):
        return '*'.join('a[%s]'%i for i in sorted(inds))
    def bits(l,v):
        return [u for i,u in enumerate(l) if v>>i & 1]
    lines = []
    def power(i,inds):
        if inds:
            lines.append(f'  SetPower(c,{i},{word(inds)});')
    def comm(j,i,inds):
        if inds:
            lines.append(f'  SetConjugate(c,{j},{i},{word([j]+inds)});')
    for i in range(3):
        power(i+1,bits(b,p[5+i])+bits(z,tails[i]))
    power(4,[5])
    power(5,bits(z,tails[6]))
    for j,v in zip(b,q):
        power(j,bits(z,v))
    for k,(i,j) in enumerate(PAIRS):
        comm(j+1,i+1,bits(b,p[8+k])+bits(z,tails[3+k]))
    for i, v in enumerate(p[11:14],1):
        comm(4,i,bits(b,v))
        comm(5,i,([7] if (v>>(len(q)-2))&1 else [])+bits(z,lin(t,v)^lin(q,v)))
    for i,d in enumerate((d1,d2,d3,t),1):
        for j,v in zip(b,d):
            comm(j,i,([7] if j==6 and i==4 else [])+bits(z,v))
    comm(6,5,bits(z,t[-1]))
    mgens = ','.join('g[%s]'%(i+1)+('*g[5]' if shift>>i & 1 else '') for i in range(3))
    name = f'cand_{index}'
    Path(name+'.g').write_text(f"""# O6 local search. Marked counts including 1: {roots(p,tails,shift,centre)}.
{name}Mark := function()
  local a,c,p,g,u,m,n;
  a:=GeneratorsOfGroup(FreeGroup({n}));
  c:=SingleCollector(a,2);
{chr(10).join(lines)}
  p:=GroupByRws(c);
  g:=Pcgs(p);
  u:=g{{[6..{n}]}};
  m:=Subgroup(p,Concatenation(u,[{mgens}]));
  n:=Subgroup(p,Concatenation(u,[g[1]*g[2]*g[3],g[4]]));
  return [p,m,n,g{{[1..3]}}];
end;
Candidate := function() return {name}Mark()[1]; end;
""",encoding='ascii')


if __name__ == '__main__':
    assert roots(SEED)==(128,192,192,192,384)
    counts = Counter()
    for p,changes in local():
        rr = roots(p)
        counts[len(changes),rr] += 1
        if len(set(rr[2:]))==1 and rr[1]<rr[2] or rr[0]==rr[1] and len(changes)<2:
            print(changes, rr)
    print(counts)
