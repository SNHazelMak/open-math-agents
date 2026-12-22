"""Linear feasibility check for quotients in the no-degree-four pattern."""
from itertools import product, permutations
from functools import lru_cache

def span(v):
    u = {0}
    for x in v:
        u |= {x^y for y in u}
    return u

def bil(x,y):
    return ((x&(y>>1)) ^ (y&(x>>1)))&7

def autos():
    for b in permutations(range(1,16),4):
        if bil(b[0],b[2]) or bil(b[0],b[3]) or bil(b[1],b[3]): continue
        d = tuple(bil(*a) for a in zip(b,b[1:]))
        if len(span(d))<8 or len(span(b))<16: continue
        yield d+tuple((x<<3)|((x&(x>>1))&7) for x in b)

def apply(vec):
    a = [0]
    for c in vec:
        a += [x^c for x in a]
    return a

AUT=tuple(autos())
print("path substitutions",len(AUT),flush=True)

@lru_cache(maxsize=None)
def canon(vec):
    # Compare the full space of linear relations, independent of codomain basis.
    a = apply(vec)
    return min(tuple(x for x in range(1,128) if not b[x])
               for m in AUT for b in [apply(a[i] for i in m)])

def restricted(v,m):
    if len(v)==m:
        yield v;return
    n = len(span(v))
    for a in range(n+1):
        yield from restricted(v+(a,),m)

# a,t basis adjusted to give [a,t]=0 on both nonexceptional lines.
# Then q=[a*a0,t]=r on line 2 after shifting the cyclic lift by z
# and optionally a*a0 by e. Keep q0=r+alpha*s+alpha*p.
R,H=16,32
cc=[0]*5
lift_count = {}
for p,s,z,e in restricted((),4):
    W=span((p,s,z,e,R))
    for alpha,u,v in product([0,1],W,W):
        if span((p,R,z,e,u,v))!=W:continue
        cc[0]+=1
        # paths z-e-t-a0, t-e-z-a, t+z-e-z-a+a0+alpha*e
        q=R^alpha*(s^p)
        gs=((p,s,q,z,e,H,u), (s,p,R,H,e,z,v), (s^p,p,R^(alpha*p),H^z,e,z,u^v^(alpha*e)))
        def pair(f):return sum(x==0 for x in (f[3],f[6]))
        if len(set(map(pair,gs)))>1:continue
        cc[1]+=1
        def depth(f):return len(span(f[:3]+(f[3],f[6])))
        if len(set(map(depth,gs)))>1:continue
        cc[2]+=1
        def leaves(f):
            D=span(f[:3])
            return sum(x in D for x in (f[3],f[6]))
        if len(set(map(leaves,gs)))>1: continue
        cc[3]+=1
        if len(set(map(canon,gs)))>1:continue
        cc[4]+=1
        assert z not in span((p,s,e,R))
        assert (p==s==0 or len(span((p,s)))==4)
        print("survivor",p,s,z,e,alpha,u,v,gs)
        # Lift from C/2C to T0/2T0: d is the possible extra t^4 direction.
        for d in (0,64):
            for P,S,Z,E,U,V in product(*({x,x^d} for x in (p,s,z,e,u,v))):
                m = span((P,R,Z,E,U,V))
                n = span((P,S,Z,E,d))
                if len(m)!=2*len(n):continue
                if len(span((P,R,E,U,V)))!=2*len(span((P,S,Z,d))):continue
                # The rank-three commutation pairing kills these squares.
                size=max(len(m),8*len(span((E,U,V,d))))
                # The three independent involutions may become dependent mod 2.
                size*=8//len(span((P,S,R)))
                lift_count[size]=lift_count.get(size,0)+1
print("counts",cc)
print("lower bounds on |T0/KJ|",lift_count)
alt=[0,0,0]
alt_size={}
H,u,v=128,32,64
for p,s,z,e,R in restricted((),5):
    for alpha in (0,1):
        alt[0]+=1
        q=R^alpha*(s^p)
        gs=((p,s,q,z,e,H,u), (s,p,R,H,e,z,v), (s^p,p,R^(alpha*p),H^z,e,z,u^v^(alpha*e)))
        if len(set(map(canon,gs)))>1:continue
        alt[1]+=1
        for d in (0,256):
            for P,S,Z,E,U,V,R1 in product(*({x,x^d} for x in (p,s,z,e,u,v,R))):
                m=span((P,R1,Z,E,U,V))
                if len(m)!=2*len(span((P,S,Z,E,d))):continue
                if len(span((P,R1,E,U,V)))!=2*len(span((P,S,Z,d))):continue
                size=max(len(m),8*len(span((E,U,V,d))))*8//len(span((P,S,R1)))
                alt_size[size]=alt_size.get(size,0)+1
                alt[2]+=1
print("independent alternative",alt,alt_size)
