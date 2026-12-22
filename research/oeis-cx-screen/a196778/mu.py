import numpy as np, math, sys
from sympy import primerange
B=int(sys.argv[3]) if len(sys.argv)>3 else 2000
qs=[q for q in primerange(5,B)]
EG=math.exp(0.5772156649)*math.log(B)
def mu196778(n):
    k=np.arange(1,n,dtype=np.int64)
    surv=np.ones((3,n-1),dtype=bool)
    for q in qs:
        a=pow(4,n,q); pk=np.array([pow(4,int(x),q) for x in range(0,0)]) if False else None
        o=1;x=4%q
        while x!=1: x=x*4%q; o+=1
        cyc=np.array([pow(4,r,q) for r in range(o)],dtype=np.int64)
        p=cyc[k%o]
        surv[0]&=((a+p-1)%q!=0); surv[1]&=((a-p+1)%q!=0); surv[2]&=((a-p-1)%q!=0)
    return surv.sum()*EG/(n*math.log(4)), int(surv.sum())
lo,hi=int(sys.argv[1]),int(sys.argv[2])
res=[]
for n in range(lo,hi+1):
    m,s=mu196778(n); res.append((m,n,s))
tot=sum(math.exp(-m) for m,_,_ in res)
res.sort()
print('sum P(zero) over',lo,hi,'=',tot)
print('lowest mu:',[(round(m,2),n,s) for m,n,s in res[:25]])
open(f'mu_{lo}_{hi}.txt','w').write('\n'.join(f'{n} {m:.4f} {s}' for m,n,s in res))
