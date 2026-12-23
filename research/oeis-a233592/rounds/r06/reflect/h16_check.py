# H16: on algebraically integral proxies (r05 data), f*p = z*K with K = A - p (A = normalized continuant).
# Claim: some prime power l^e || num(K/f) has l^(e+1) | f.
import json
from fractions import Fraction as F
from sympy import factorint
def mats(I):
    M=[[1,0],[0,1]]
    for d in I: M=[[M[0][0]*d+M[0][1], M[0][0]*d],[M[1][0]*d+M[1][1], M[1][0]*d]]
    return M[0][0]+M[1][0]
for L in (5,6,7,8):
    recs=json.load(open(f'../../r05/D-lowerbound-data/data-{L}.json'))['lengths'][str(L)]['records']
    tot=holds=fails=trivial=0; ex=[]
    for r in recs:
        dig=r['digits']; z=r['z']; f=r['f']
        I=dig[0:L-2] if L%2 else dig[1:L-2]
        p=1
        for x in I: p*=x
        A=mats(I); K=A-p
        assert f*p==z*K
        num=F(K,f).numerator
        tot+=1
        if num==1: trivial+=1; continue
        ok=any(f%(l**(e+1))==0 for l,e in factorint(num).items())
        if ok: holds+=1
        else:
            fails+=1
            if len(ex)<3: ex.append((dig,r['q'],'f',f,'z',z,'K',K,'p',p,'K/f',F(K,f)))
    print(L,'records',tot,'K/f num=1',trivial,'some l^(e+1)|f',holds,'none',fails,ex)
