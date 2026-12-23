import random
from math import gcd
from functools import reduce
def mm(X,Y):
    return [[X[0][0]*Y[0][0]+X[0][1]*Y[1][0],X[0][0]*Y[0][1]+X[0][1]*Y[1][1]],[X[1][0]*Y[0][0]+X[1][1]*Y[1][0],X[1][0]*Y[0][1]+X[1][1]*Y[1][1]]]
def vp(n,p):
    c=0
    while n%p==0: n//=p;c+=1
    return c
def cont(w):
    M=[[1,0],[0,1]]
    for b in w: M=mm(M,[[b,b],[1,0]])
    return reduce(gcd,[M[0][0],M[0][1],M[1][0],M[1][1]])
p=3
tab={}
bad=0
for t in range(200000):
    L=random.randint(2,5)
    w=sorted(random.randint(1,300) for _ in range(L))
    key=tuple(vp(b,p) for b in w)
    v=vp(cont(w),p)
    if key in tab and tab[key]!=v: bad+=1
    tab.setdefault(key,set() if False else v)
print("inconsistent",bad)
# stack model guess: each step pops min(prev residual, v)?
def stack(vs):
    # walk: stack of edge counts per step; step i: pop up to vs[i] edges from top only if top belongs to step i-1
    st=[];tot=0
    for v in vs:
        rem=v
        if st:
            m=min(st[-1],rem); st[-1]-=m; rem-=m; tot+=m
            if st[-1]==0: st.pop()
        if rem: st.append(rem)
    return tot
mis=0
for key,v in tab.items():
    if stack(key)!=v: mis+=1; 
    if mis and mis<6 and stack(key)!=v: print(key,v,stack(key))
print("stack-model mismatches",mis,"of",len(tab))
