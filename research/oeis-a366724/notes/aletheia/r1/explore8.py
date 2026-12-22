import sys
def pts(k):
    P=[0]
    for r in range(1,k):
        for s in range(1,r+1): P.append(P[-1]+k+1-r)
    P.append(P[-1]+1); return P
T=lambda n:n*(n+1)//2
def rho(m):  # row of gap m (m>=1)
    r=1
    while not (T(r-1)<m<=T(r)): r+=1
    return r
worst=None
for k in range(3,int(sys.argv[1])+1):
    K=k+1
    P=pts(k); idx={p:i for i,p in enumerate(P)}; n=len(P)
    for b in range(n):
        for a in range(b):
            d=P[b]-P[a]
            if P[a]-d in idx: continue
            ind=[a]; x=P[a]+d
            while x in idx: ind.append(idx[x]); x+=d
            L=len(ind)-1
            # classify steps: block step if window inside one row
            blocks=[] # list of (row, v, count)
            for i in range(1,L+1):
                r1=rho(ind[i-1]+1); r2=rho(ind[i])
                if r1==r2:
                    v=ind[i]-ind[i-1]
                    if blocks and blocks[-1][0]==r1 and blocks[-1][3]==i-1:
                        blocks[-1][2]+=1; blocks[-1][3]=i
                    else: blocks.append([r1,v,1,i])
            for t in range(1,len(blocks)+1):
                z,v,B,iend=blocks[t-1]
                bound=v-t+sum(bb[2] for bb in blocks[:t])
                if iend>bound: print('countbound wrong',k,d,ind,blocks)
                sl=z-bound
                if worst is None or sl<worst[0]: worst=(sl,k,d,ind,blocks[:t])
print(worst)
