from clean import T_of
def AB(n,q):
    A,B=1,0
    for _ in range(n): A,B = A+B*q, A+B+B*q
    return A,B
def solve_q(n,eps):
    lo,hi=1,2
    while sum(AB(n,hi)[k]*(hi if k else 1) for k in (0,1)) < eps: hi*=2
    while lo<hi:
        mid=(lo+hi)//2; A,B=AB(n,mid)
        if A+mid*B<eps: lo=mid+1
        else: hi=mid
    A,B=AB(n,lo)
    return lo if A+lo*B==eps else None
def find(L,BMAX,NMAX):
    out=[]
    def rec(prefix):
        if len(prefix)==L-1:
            al,be,ga,de=T_of(prefix); p=1
            for x in prefix: p*=x
            E=al*de+be*ga
            if E%p: return
            for n in range(1,NMAX+1):
                q=solve_q(n,E//p)
                if q is None: continue
                A,B=AB(n,q); th=p*B
                if (2*be*de)%th: continue
                t=2*be*de//th
                if t<prefix[-1] or t>=q: continue
                out.append((prefix+[t],q,n))
            return
        lo=prefix[-1] if prefix else 1
        for x in range(lo,BMAX+1): rec(prefix+[x])
    rec([])
    return out
