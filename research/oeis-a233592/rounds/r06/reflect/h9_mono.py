import itertools, sys
from fractions import Fraction as F
def qratio(word):
    A,B,C,D=1,0,0,1
    for b in word:
        A,B,C,D=A*b+B,A*b,C*b+D,C*b
    den=2*A*C-A*D-B*C
    if den<=0: return None
    num=2*B*D
    if num%den: return None
    return num//den
def mono_words(n,bd):
    def rec(pref,lo):
        if len(pref)==n: yield pref; return
        for b in range(lo,bd+1): yield from rec(pref+(b,),b)
    yield from rec((),1)
tot=0; odd=[]; strict=0
for n,bd in [(3,400),(4,80),(5,30),(6,16),(7,10),(8,7)]:
    c=0
    for w in mono_words(n-1,bd):
        q=qratio((1,)+w)
        if q is None: continue
        c+=1
        if q%2: odd.append((w,q))
        if w[-1]<q: strict+=1
    print(n,bd,'integral',c,flush=True); tot+=c
print('total',tot,'with t<q',strict,'odd',odd[:20])
