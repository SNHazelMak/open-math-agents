"""Reconstruct Pauli stabilizers in marginal-derived coordinates and logical amplitudes."""
from frame import *
from collections import Counter

IDX = np.arange(2**16)

def fwht(v):
    a = v.copy()
    n = 1
    while n < len(v):
        x = a.reshape(-1,2,n)
        p = x[:,0].copy()
        x[:,0] += x[:,1]
        x[:,1] = p-x[:,1]
        n *= 2
    return a

def rref(rows):
    rows=[int(r) for r in rows if r]
    piv=[]
    while rows:
        p=max(rows); k=p.bit_length()-1
        rows=[r^p if r>>k&1 else r for r in rows]
        piv=[r^p if r>>k&1 else r for r in piv]+[p]
        rows=list(filter(None,rows))
    return piv

def span(rows):
    s=[0]
    for r in rows:s += [v^r for v in s]
    return s

def parity(a):
    return int(a).bit_count()%2

def reconstruct(s):
    anchors = frame(operators(s)[:2])
    us=[anchors[i%2] for i in range(8)]
    t=local(s,us)
    m=fwht(abs(t)**2)
    active=np.flatnonzero(abs(m)>1e-5)
    L=rref(active)
    print("Z correlators",[(hex(z),round(m[z],8)) for z in active])
    shifts=rref(a for a in range(len(t)) if all(parity(a&b)==0 for b in L))
    gens=[]
    for z in active:
        if z and abs(m[z])>.999999:
            gens.append((0,int(z),0 if m[z]>0 else 2))
    def tryshift(a,verbose=False):
        F=fwht(t.conj()[IDX^a]*t)
        b=int(abs(F).argmax()); v=F[b]
        if verbose: print("shift",hex(a),hex(b), round(abs(v),8), np.round(v,8))
        if abs(v)>.999999:
            assert abs(v-(1j)**round(np.angle(v)/(np.pi/2)))<1e-5
            return (int(a),b,int(round(np.angle(v)/(np.pi/2)))%4)
    remaining=[]
    for a in shifts:
        h=tryshift(a,True)
        if h:gens.append(h)
        else:remaining.append(a)
    extra=[]
    for a in span(remaining):
        if a in span(extra):continue
        h=tryshift(a)
        if h:gens.append(h);extra.append(a)
    return t,us,gens

if __name__=="__main__":
    t,us,g=reconstruct(np.load(SOURCE).ravel())
    print("raw generators",g)
    shifts=[a for a,b,k in g if a]
    ss=span(shifts)
    support=set(np.flatnonzero(abs(t)>1e-5)); reps=[]
    while support:
        x=min(support); reps.append(x); support.difference_update(x^a for a in ss)
    print("reps",list(map(hex,reps)))
    val=t[reps]*len(ss)**.5; val*=np.exp(-1j*np.angle(val[0])); print("logical coordinates",np.round(val,7))
