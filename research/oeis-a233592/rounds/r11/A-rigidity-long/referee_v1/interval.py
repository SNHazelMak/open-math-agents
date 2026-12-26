from itertools import combinations_with_replacement as cwr
from fractions import Fraction as Q
def regs(ds):
    A,B,C,D=1,0,0,1
    for z in ds: A,B,C,D=(A+B)*z,A,(C+D)*z,C
    return A,B,C,D
cnt=0
for n,cap in ((3,25),(4,18),(5,11),(6,8)):
    for ds in cwr(range(1,cap+1),n):
        A,B,C,D=regs(ds); a=ds[0]
        for r in (Q(A,C),Q(A+2*B,C+2*D)):
            assert 1<r<1+Q(1,a),ds
        cnt+=1
print('interval check ok on',cnt,'words')
