import sys
def pts(k):
    P=[]; lab=[]
    pos=0; P.append(0); lab.append((1,0))
    for r in range(1,k):
        G=k+1-r
        for s in range(1,r+1):
            pos+=G; P.append(pos); lab.append((r,s))
    pos+=1; P.append(pos); lab.append((k,1))
    return P,lab
viol=0
for k in range(2,int(sys.argv[1])+1):
    P,lab=pts(k); S=set(P); idx={p:i for i,p in enumerate(P)}
    n=len(P)
    # longest AP ending at each point j with each step: dp
    best_end={}
    for b in range(n):
        for a in range(b):
            d=P[b]-P[a]
            # length of AP ending at b with step d
            L=1; x=P[b]-d
            while x in S: L+=1; x-=d
            r,s=lab[b]
            bound=max(r-1,s)
            if L-1>bound:
                viol+=1
                if viol<10: print('viol k',k,'end',(r,s),'L',L,'d',d)
print('violations',viol)
