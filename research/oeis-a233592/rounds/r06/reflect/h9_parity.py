# H9/H10/H11: trace-zero ratio q = 2BD/(2AC-AD-BC) for M = K_{b0}..K_{b_{n-1}}
import itertools, random, sys
from fractions import Fraction as F
def qratio(word):
    A,B,C,D=1,0,0,1
    for b in word:
        A,B,C,D=A*b+B,A*b,C*b+D,C*b
    den=2*A*C-A*D-B*C
    if den==0: return None
    return F(2*B*D,den)
# check depth-3 closed form
for d0 in range(1,30):
    for d1 in range(1,30):
        assert qratio((1,d1,d0))==F(2*d0*d0*(d1+1),2*d1*(d0+1)+d0)
odd=[]; cnt=0; h11=[]
def test(word, mono):
    global cnt
    q=qratio(word)
    if q is None or q<=0 or q.denominator!=1: return
    cnt+=1
    q=int(q)
    t=word[-1]
    if q%2==1: odd.append((word,q,mono))
    if mono and len(word)>=3 and q>=2*t: h11.append((word,q))
for n,bd in [(3,40),(4,15),(5,8),(6,6),(7,4)]:
    for w in itertools.product(range(1,bd+1),repeat=n-1):
        word=(1,)+w
        mono=all(word[i]<=word[i+1] for i in range(1,n-1))
        test(word,mono)
random.seed(1)
for _ in range(200000):
    n=random.randint(4,9)
    w=[random.randint(1,40) for _ in range(n-1)]
    test((1,)+tuple(w), False)
    w.sort(); test((1,)+tuple(w), True)
print('integral positive q count',cnt)
print('odd q examples',len(odd),odd[:15])
print('odd q with monotone word',[o for o in odd if o[2]][:15])
print('H11 violations (mono, q>=2t)',len(h11),h11[:5])
