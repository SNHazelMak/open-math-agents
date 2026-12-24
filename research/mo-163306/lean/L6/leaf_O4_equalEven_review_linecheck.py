import random, sys
from itertools import product
seed=int(sys.argv[1]); trials=int(sys.argv[2]); mode=sys.argv[3] if len(sys.argv)>3 else "real"
random.seed(seed)
def bit(z,i): return (z>>i)&1
def ev(th,r,c):
    out=0
    for i in range(len(th)):
        if bit(r,i):
            for j in range(len(th[0])):
                if bit(c,j): out^=th[i][j]
    return out
def rk(vs):
    piv={};r=0
    for v in vs:
        while v:
            h=v.bit_length()-1
            if h in piv: v^=piv[h]
            else: piv[h]=v; r+=1; break
    return r
def param(L,S,X,M,e):
    a,d,b=bit(L,1),bit(S,1),bit(X,1); c=bit(M,1)^a
    return ((a,b,L),(L^c,X,M),(d,e,S))
def ranks_ok(th,nr,nc):
    for r in range(1,1<<nr):
        if rk([ev(th,r,c) for c in range(1<<nc)])<2: return False
    for c in range(1,1<<nc):
        if rk([ev(th,r,c) for r in range(1<<nr)])<2: return False
    return True
def rand_inv(n):
    while True:
        Mx=[random.randrange(1,1<<n) for _ in range(n)]
        if rk(Mx)==n: return Mx
def apply(Mx,x): # x coords -> sum of Mx[i] for bits i
    o=0
    for i in range(len(Mx)):
        if bit(x,i): o^=Mx[i]
    return o
def profile(rowsf):  # rowsf: function rowcombo(1..7), col(0..15) -> value
    sizes={};ok=True
    for r in range(1,8):
        sizes[r]=len(set(rowsf(r,c) for c in range(16)))
        if sizes[r]<4: return None
    return sorted(tuple(sorted(sizes[r] for r in range(1,8) if rowsf(r,c)==0)) for c in range(1,16))
stats=dict(valid_theta=0,consistent=0,lines_valid=0,equal=0)
for _ in range(trials):
    th=param(*[random.randrange(1<<6) for _ in range(4)],random.randrange(2))
    if not ranks_ok(th,3,3): continue
    stats['valid_theta']+=1
    PH=rand_inv(3); PC=rand_inv(3)
    beta=lambda h,cb: ev(th,apply(PC,cb),apply(PH,h))
    f0s=[h for h in range(1,8) if rk([beta(h,c) for c in range(8)])==2]
    if not f0s: continue
    f0=random.choice(f0s)
    wb=[c for c in range(1,8) if beta(f0,c)==0][0]
    # pencil: Lambda = span(l,m) = row coords 1,2,3
    rs=[r for r in (1,2,3) if rk([ev(th,r,c) for c in range(8)])==2]
    r=random.choice(rs); s=random.choice([x for x in (1,2,3) if x!=r])
    # phi: C/R (bit0=u, bits1-3 = cbar) -> B/U, linear, kernel exactly <(0,wb)>
    while True:
        img=[random.randrange(8) for _ in range(4)]
        phi=lambda c: apply(img,c)
        ker=[c for c in range(16) if phi(c)==0]
        if sorted(ker)==sorted([0,wb<<1]): break
    # iota2 on span of theta|Lambda outputs, consistent with f0 row
    d={0:0}
    def add(dct,v,z):
        if v in dct:
            return dct if dct[v]==z else None
        if z in dct.values(): return None
        return {**dct, **{k^v:t^z for k,t in dct.items()}}
    good=True
    for c in range(16):
        d=add(d,ev(th,r,phi(c)),beta(f0,c>>1))
        if d is None: good=False;break
    if not good: continue
    stats['consistent']+=1
    bspan=sorted(set(beta(h,c) for h in range(8) for c in range(8)))
    for c in range(16):
        v=ev(th,s,phi(c))
        if v in d: continue
        while True:
            if random.random()<0.6: z=random.choice(bspan)
            else: z=random.randrange(1<<10)
            if z not in d.values(): break
        d=add(d,v,z)
    if mode=="real":
        trow=lambda c: d[ev(th,s,phi(c))]
    else: # negative control: t-row random linear with zero on w, ignoring theta
        ti=[random.randrange(1<<10) if i!=1 else 0 for i in range(4)]
        trow=lambda c: apply(ti,c) if False else apply([ti[0]]+[0]+ti[2:],c) if False else None
        # random linear map C/R->V killing (0,wb)
        while True:
            tim=[random.choice(bspan+[random.randrange(1<<10)]) for _ in range(4)]
            if apply(tim,wb<<1)==0: break
        trow=lambda c,tim=tim: apply(tim,c)
    hs=[h for h in range(1,8) if h!=f0]
    lines=[]; seenc=set()
    for h in hs:
        key=frozenset([h,h^f0])
        if key in seenc: continue
        seenc.add(key); lines.append(h)
    profs=[]
    for h in lines:
        rows=[trow, lambda c: beta(f0,c>>1), lambda c,h=h: beta(h,c>>1)]
        rf=lambda rr,c: (rows[0](c) if rr&1 else 0)^(rows[1](c) if rr&2 else 0)^(rows[2](c) if rr&4 else 0)
        profs.append(profile(rf))
    if any(p is None for p in profs): continue
    stats['lines_valid']+=1
    if profs[0]==profs[1]==profs[2]: stats['equal']+=1
print(mode,stats)
