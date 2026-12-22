# A190786: sigma(2m-1) = 3m forces m even?  m odd => 2m-1 = s^2 (odd square). Search s odd: 2*sigma(s^2) == 3*(s^2+1).
import numpy as np, numba, sys, time
S=int(sys.argv[1])
@numba.njit(cache=True)
def spf_sieve(n):
    spf=np.zeros(n+1,np.int32)
    for i in range(2,n+1):
        if spf[i]==0:
            for j in range(i,n+1,i):
                if spf[j]==0: spf[j]=i
    return spf
@numba.njit(cache=True)
def scan(S,spf):
    out=[]
    for s in range(1,S+1,2):
        x=s; sig=1
        while x>1:
            p=spf[x]; e=0
            while x%p==0: x//=p; e+=1
            # sigma(p^(2e)) = (p^(2e+1)-1)/(p-1) as float-safe int via loop
            t=1; pk=1
            for _ in range(2*e): pk*=p; t+=pk
            sig*=t
        if 2*sig==3*(s*s+1): out.append(s)
    return out
t=time.time(); spf=spf_sieve(S); print('sieve',time.time()-t,flush=True)
print('solutions s:',scan(S,spf), 'time',time.time()-t)
