import numpy as np, sys, time
B0=int(sys.argv[1]); B=int(sys.argv[2])
def Pf(n): return (n-1)*(n**3+3*n**2-10*n+72)
def Pm(n):
    n=n.astype(np.uint64)
    return (n-np.uint64(1))*(n*n*n+np.uint64(3)*n*n-np.uint64(10)*n+np.uint64(72))
np.seterr(over='ignore')
t0=time.time()
for b in range(B0,B+1):
    bf=float(b); pb=Pf(bf)
    cmax=int(bf*1.19)+5
    c=np.arange(b+1,cmax,dtype=np.float64)
    t=2*pb-Pf(c)
    m=t>=-1
    c=c[m]; t=t[m]
    if len(c)==0: continue
    ar=np.floor(np.sqrt(np.sqrt(np.maximum(t,0))))
    pbm=Pm(np.array([b],dtype=np.uint64))[0]*np.uint64(2)
    cm=Pm(c.astype(np.uint64))
    for off in (-2,-1,0,1,2):
        aa=ar+off
        ok=(aa>=1)&(aa<b)
        eq=(Pm(np.maximum(aa,0).astype(np.uint64))+cm==pbm)&ok&(np.abs(Pf(aa)+Pf(c)-2*pb)<1e15)
        if eq.any():
            for i in np.nonzero(eq)[0]: print('SOL',int(aa[i]),b,int(c[i]),flush=True)
    eq1=(cm+np.uint64(24)==pbm)
    if eq1.any(): print('SOL1',b,c[eq1],flush=True)
    if b%20000==0: print('at',b,time.time()-t0,flush=True)
print('done',B0,B)
