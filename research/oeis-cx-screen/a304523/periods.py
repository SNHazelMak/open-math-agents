from sympy import primerange
from collections import Counter
for p in primerange(3,80):
    m=p*p
    a,b=2%m,1%m; L=[]
    for k in range(3*20000):
        L.append(a); a,b=b,(a+b)%m
    a3=L[0::3]
    T=next(t for t in range(1,len(a3)-200) if a3[t:t+200]==a3[:200])
    c=Counter(a3[:T]); r,mult=c.most_common(1)[0]
    print(p,'T=',T,'best',r,'kills',mult,'/',T,round(mult/T,3),flush=True)
