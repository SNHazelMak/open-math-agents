"""Sparse modular elimination of support incidence equations."""
from collections import defaultdict, Counter
from itertools import combinations
from rectangle_core_gpt62astra_r2 import prop, high, sub
from period2_gpt62astra_r2 import census

def pi(w):
    a,b,c,d,e,f,g,h=w
    return d,a,b,c,h,e,f,g

def seed(ws,required):
    def key(w):return min(w,pi(w),pi(pi(w)),pi(pi(pi(w))))
    ids={w:i for i,w in enumerate(sorted(set(map(key,ws))))}
    eq=[]
    for C in combinations(range(8),4):
        groups=[[] for _ in range(256)]
        for w in ws:groups[sub(w,C)].append(ids[key(w)])
        eq.extend((v,2) for v in groups)
    for i in range(8):
        groups=defaultdict(list)
        for w in ws:groups[high(w),w[i]%2].append(ids[key(w)])
        eq.extend((v,2) for v in groups.values())
    eq.extend(([ids[key(w)]],1) for w in required)
    return len(ids), sorted(set((tuple(sorted(v)),b) for v,b in eq),key=lambda q:(len(q[0]),q))

def rref(n,eq,p):
    # Binary bit planes for F_2 and F_3 coefficients.
    # The last column is the RHS. Eliminate least set coefficient first.
    piv={}
    mask=(1<<n)-1
    trace=[]; tag={}
    def add(x,y,z,t):
        # vector x+2y plus z+2t
        if p==2:return x^z,0
        u=~(x|y); v=~(z|t)
        return (u&z)|(x&v)|(y&t), (u&t)|(y&v)|(x&z)
    for j,(vs,b) in enumerate(eq):
        x=y=0
        for i,k in Counter(vs+(n,)*b).items():
            if k%p==1:x|=1<<i
            if k%p==2:y|=1<<i
        while (q:=(x|y)&mask):
            low=q&-q
            if low not in piv:
                piv[low]=(y,x) if y&low else (x,y)
                break
            z,t=piv[low]
            if p==3 and x&low:z,t=t,z
            x,y=add(x,y,z,t)
        else:
            if x|y:
                print("INCONSISTENT mod",p,"at row",j,"pivots",len(piv));return
    fixed=Counter()
    forced={}
    for low,(x,y) in sorted(piv.items(),reverse=True):
        q=(x|y)&mask&~low
        while q:
            v=q&-q
            q-=v
            if v in piv:
                z,t=piv[v]
                if p==3 and x&v:z,t=t,z
                x,y=add(x,y,z,t)
        piv[low]=x,y
        if ((x|y)&mask)==low:
            answer=(x>>n)+2*(y>>n)
            fixed[answer]+=1;forced[low.bit_length()-1]=answer
    print("mod",p,"rank",len(piv),"dimension",n-len(piv),"forced",sorted(fixed.items()))
    return piv,forced

if __name__=="__main__":
    for ws,m in census():
        if len(ws)==32:
            w,req=prop(set(ws))
            n,eq=seed(w,req)
            print("Orbit variables",n,"equations",len(eq))
            for p in (2,3):rref(n,eq,p)
