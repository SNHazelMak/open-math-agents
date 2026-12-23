# Fast search of (i)-solutions on the unit branches eta=(1+omega)^n, n=1..NMAX.
# eta = X + Y*omega, X + q*Y = E/P', Y = theta/P' = 2*be*de/(P'*t).
# usage: py -X utf8 branchsearch.py L BMAX [NMAX]
import sys
from clean import T_of, info, chain_check
L=int(sys.argv[1]); BMAX=int(sys.argv[2]); NMAX=int(sys.argv[3]) if len(sys.argv)>3 else 6
def AB(n,q):
    A,B=1,0
    for _ in range(n): A,B = A+B*q, A+B+B*q   # (A+B w)(1+w) = A + (A+B)w + B w^2, w^2=qw+q
    return A,B
cnt={}; hits=[]; sols=[]
def solve_q(n,eps):
    lo,hi=1,2
    while AB(n,hi)[0]+hi*AB(n,hi)[1] < eps: hi*=2
    while lo<hi:
        mid=(lo+hi)//2
        A,B=AB(n,mid)
        if A+mid*B < eps: lo=mid+1
        else: hi=mid
    A,B=AB(n,lo)
    return lo if A+lo*B==eps else None
def rec(prefix):
    if len(prefix)==L-1:
        al,be,ga,de=T_of(prefix); p=1
        for x in prefix: p*=x
        E=al*de+be*ga
        if E%p: return
        eps=E//p
        for n in range(1,NMAX+1):
            q=solve_q(n,eps)
            if q is None: continue
            A,B=AB(n,q); th=p*B
            if (2*be*de)%th: continue
            t=2*be*de//th
            if t<prefix[-1] or t>=q: continue
            w=prefix+[t]
            assert q*(E*t+2*be*de)==2*al*ga*t*t
            cnt[n]=cnt.get(n,0)+1
            d=info(w,q)
            if d['a0']<=w[0]: hits.append((w,q,n))
            if n>=2: sols.append((w,q,n,d['a0']))
        return
    lo=prefix[-1] if prefix else 1
    for x in range(lo,BMAX+1): rec(prefix+[x])
rec([])
print('L',L,'BMAX',BMAX,'branch counts',cnt,'(ii)-hits',hits)
for s in sols: print(s)
