import random, math, sys
from math import isqrt
def ltb(k):  # largest triangular number < k
    j=(isqrt(8*k+1)-1)//2   # largest j with j(j+1)/2 <= k
    if j*(j+1)//2 >= k: j-=1
    return j*(j+1)//2
def f(k): return k//2 if k%2==0 else k+ltb(k)
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
stats=[]
for e in (6,9,12,18,30,60):
    for t in range(200):
        n=random.randrange(10**e,10**(e+1)); x=n; steps=0; seen={}
        while x>=10**6 and steps<10**6:
            x=f(x); steps+=1
        stats.append((e,steps,x<10**6))
    ok=sum(1 for s in stats if s[0]==e and s[2]); avg=sum(s[1] for s in stats if s[0]==e)/200
    print(e, 'descended', ok, '/200 avg steps', round(avg), flush=True)
# small n: check all reach 1 or 9
bad=[]
for n in range(1,200000):
    x=n; s=0
    while x not in (1,9) and s<10**5: x=f(x); s+=1
    if x not in (1,9): bad.append(n)
print('small bad', bad[:10])
