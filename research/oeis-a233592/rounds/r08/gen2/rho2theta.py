# Fast enumeration of rho=2 nodes: word w=(b_1..b_L) nondecreasing; q is forced (linear equation).
# Check lemma: den(R) >= 2*b_1 when b_1>=2, where x_1 = R + sqrt(R^2+R).
from fractions import Fraction as F
from math import gcd
import sys
def word_matrix(w):
    A,B,C,D=1,0,0,1
    for b in w:
        A,B,C,D = A*b+B, A*b, C*b+D, C*b
    return A,B,C,D
LMAX=int(sys.argv[1]); BMAX=int(sys.argv[2])
cnt=0; viol=[]; theta_rec=[]; best=None
def rec(w):
    global cnt,best
    if len(w)>=2:
        A,B,C,D=word_matrix(w)
        den=-2*A*C+B*C+A*D-2*A*A+2*A*B
        num=-2*B*(B+D)
        if den!=0 and num%den==0:
            q=num//den
            if q>w[-1]:
                Dq=q*q+4*q
                # x_1=(A al+B)/(C al+D), al=(q+S)/2 ; R = Tr(x_1)/2 = rational part
                n0,n1=F(A*q,2)+B,F(A,2); d0,d1=F(C*q,2)+D,F(C,2)
                N=d0*d0-d1*d1*Dq
                R=(n0*d0-n1*d1*Dq)/N
                Y=(n1*d0-n0*d1)/N
                assert R*R+R==Y*Y*Dq, (w,q)
                cnt+=1
                b1=w[0]
                th=Y/R; nn=th.denominator; c2=1
                for cc in range(1,q+3):
                    if Dq%(cc*cc)==0: c2=cc
                red=nn//gcd(nn,c2)
                theta_rec.append((red/b1,tuple(w),q,th,c2,red))
                if b1>=2:
                    r=F(R.denominator,b1)
                    if best is None or r<best[0]: best=(r,tuple(w),q,R)
                    if R.denominator<2*b1: viol.append((tuple(w),q,R))
    if len(w)==LMAX: return
    lo=w[-1] if w else 1
    hi=BMAX if len(w)<LMAX-1 else BMAX*40
    for b in range(lo, (BMAX if len(w)<LMAX-1 else BMAX)+1):
        rec(w+[b])
rec([])
print('rho2 nodes',cnt,'violations',len(viol),viol[:10]); print('min den/b1',best)

theta_rec.sort(); print('min n/gcd(n,c)/b1:', theta_rec[:6])

