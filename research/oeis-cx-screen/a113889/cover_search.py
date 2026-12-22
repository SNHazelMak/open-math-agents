# Covering-congruence search for A113889: primes p such that 7...7 (k sevens) followed by p is composite for all k >= 1.
import sys
from sympy import primerange, n_order, isprime
LIM=int(sys.argv[1]) if len(sys.argv)>1 else 10**6
Ls=[6,12,24,36,60,72,120]
Q={}
for q in primerange(3,10**6):
    if q==5: continue
    if q!=3 and pow(10,120,q)!=1: continue
    o = 3 if q==3 else n_order(10,q)
    for L in Ls:
        if L%o==0: Q.setdefault(L,[]).append((q,o))
inv9={q:pow(9,-1,q) for L in Q for q,_ in Q[L] if q!=3}
def res(q,o,p,d):
    s=set()
    for k in range(o):
        kk=k if k>0 else o
        if q==3: r=(7*kk+p)%3
        else: r=(7*(pow(10,kk,q)-1)*inv9[q]*pow(10,d,q)+p)%q
        if r==0: s.add(k)
    return s
hits=[]
for p in primerange(11,LIM):
    d=len(str(p))
    for L in Ls:
        cov=set()
        for q,o in Q[L]:
            for k in res(q,o,p,d):
                cov.update(range(k,L,o))
            if len(cov)==L: break
        if len(cov)==L:
            hits.append((p,L)); print(p,L,flush=True); break
print('done',len(hits))

