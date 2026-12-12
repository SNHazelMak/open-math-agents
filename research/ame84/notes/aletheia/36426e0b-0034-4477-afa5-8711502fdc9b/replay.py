"""Reproduce the signed orbit basis, archive, cut errors, and LU match to the radical state."""
from model import *
from hashlib import sha256
import argparse
import math

def orbit_readback(s):
    p=np.argsort(np.arange(65536).reshape(SHAPE).transpose(np.argsort(PI)).ravel())
    d=np.indices(SHAPE).reshape(8,-1)
    ph=1-2*((d[0]//2+d[1]//2)%2)
    seen=set();count=Counter();rec=np.zeros_like(s);coeff=[]
    for r in range(len(s)):
        if r in seen:continue
        x=r;k=1;words=[];factors=[]
        while x not in seen:
            seen.add(x); words.append(x);factors.append(k)
            x=int(p[x]); k*=1j*ph[x]
        assert x==r
        n=len(words);sgn=int((k*(-1j)**n).real)
        count[n,sgn]+=1
        if k==1:
            b=np.array(factors)/np.sqrt(n)
            c=np.vdot(b,s[words]);rec[words]=b*c;coeff.append(c)
    return count,rec,np.array(coeff)

def fit():
    # Frozen gauge rounded to 8 significant decimal places, then polar-repaired
    # per 2x2 block; independent of nonunique eigenvector phases in frame discovery.
    blocks=[
        [[.789310331,-.258913823+.556734078j],[.294031524+.539012676j,.787690522-.050541462j]],
        [[.329754407-.456715652j,.371765671+.737877449j],[-.133011783-.815463494j,-.535241224-.175624566j]],
        [[.658283730,-.239529264-.713644353j],[-.752683082+.011432819j,-.218918024-.620815889j]],
        [[-.278285199-.565173636j,-.774713746-.054357347j],[-.594935359+.499187367j,-.106902592-.620834702j]],
    ]
    us=[]
    for k in (0,2):
        u=np.zeros((4,4),complex)
        for i in (0,1):
            a,_,b=np.linalg.svd(blocks[k+i]);u[2*i:2*i+2,2*i:2*i+2]=a@b
        us.append(u)
    return [us[i%2] for i in range(8)]

def errors(s):
    norm=math.fsum(abs(z)**2 for z in s)
    s=s/np.sqrt(norm)
    return np.array([16*np.linalg.norm(m@m.conj().T-np.eye(256)/256)
                     for c in CUTS for m in [flat(s,c)]])

if __name__=="__main__":
    a=argparse.ArgumentParser()
    a.add_argument('--emit',action='store_true',help="write canonical_state.npy in this work-product folder")
    args=a.parse_args()
    for p in (SOURCE,TEAM/'shared_best.npy',ROOT/'evo'/'best_state.npy',TEAM/'symmetry'/'cand_V1_44.npy'):
        print(p.name,sha256(p.read_bytes()).hexdigest())
    assert sha256(SOURCE.read_bytes()).hexdigest()=='6880649225bf4b18169d462abe08c1e53883e286d2ea35cd931cfa74a1da698e'
    s=np.load(SOURCE).ravel()
    print("candidate distance",np.linalg.norm(s-np.load(TEAM/'symmetry'/'cand_V1_44.npy').ravel()))
    count,t,c=orbit_readback(s)
    print("signed orbits",sorted(count.items()),"dim",len(c),"nonzero coefficients",np.count_nonzero(c))
    print("support",np.count_nonzero(s),"including zero, 9-decimal modulus bins",len(set(np.abs(s).round(9))))
    print("T residual",np.linalg.norm(sym(s)+1j*s),"orbit reconstruction residual",np.linalg.norm(t-s))
    v=encode(vals());us=fit();x=local(s,us);ov=np.vdot(v,x)
    delta=np.linalg.norm(x-v*ov/abs(ov))
    print("fixed two-gate LU residual (phase removed)",delta)
    assert delta<1e-6
    for name,y in [('archive',s),('radical',v)]:
        e=errors(y)
        print(name,"cut range",e.min(),e.max(),"max abs delta",max(abs(e-(2*np.sqrt(3)-3))))
    if args.emit:np.save(HERE/'canonical_state.npy',v.reshape(SHAPE))
