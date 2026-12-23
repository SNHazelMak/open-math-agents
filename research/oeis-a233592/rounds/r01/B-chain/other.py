import sys
from clean import *
L=int(sys.argv[1]); BMAX=int(sys.argv[2]); BMIN=int(sys.argv[3]) if len(sys.argv)>3 else 1
dist=0; nother=0; nii=0
def rec(prefix):
    global dist,nother,nii
    if len(prefix)==L-1:
        al,be,ga,de=T_of(prefix)
        P=1
        for x in prefix: P*=x
        for b,q in lastdigits(prefix):
            w=prefix+[b]; d=info(w,q)
            if d['a0']<=w[0]: nii+=1; print('II!!',w,q,flush=True)
            if 2*be*de == P*b: dist+=1
            else:
                nother+=1; print(w,q,'h',q-b,'a0',d['a0'],'c',d['c'],flush=True)
        return
    lo=prefix[-1] if prefix else BMIN
    hi=BMAX if prefix else BMAX
    for x in range(lo,hi+1): rec(prefix+[x])
rec([])
print('distinguished',dist,'other',nother,'(ii)',nii)
