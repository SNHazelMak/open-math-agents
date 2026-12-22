import sys
from collections import defaultdict
N=int(sys.argv[1])
a=[None,1]
pos=defaultdict(list); pos[1].append(1)
def longest(P):
    # longest AP in sorted list P
    S=set(P); best=1
    n=len(P)
    for i in range(n):
        for j in range(i+1,n):
            d=P[j]-P[i]; 
            if P[i]-d in S: continue
            L=2; x=P[j]+d
            while x in S: L+=1; x+=d
            best=max(best,L)
    return best
for n in range(2,N+1):
    v=a[n-1]
    a.append(longest(pos[v])); pos[a[n]].append(n)
print(' '.join(map(str,a[1:])))
