"""Exact certificate for the cap tree.  All polynomials have ascending coefficients."""
from fractions import Fraction as F
from itertools import zip_longest
from math import floor, ceil
from sys import argv


def sub(p, r):
    return [a-b for a, b in zip_longest(p, r, fillvalue=F(0))]


def prod(p, r):
    out = [F(0)]*(len(p)+len(r)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(r):
            out[i+j] += a*b
    return out


def affine(a, b):
    return [a, b-2*a, a]


def enclose(p, t):
    return sum(abs(c)*t**i for i, c in enumerate(p))


def shape(p, r, t):
    a = p[0]/r[0]
    b = 2*a+(p[1]-a*(r[1] if len(r)>1 else 0))/r[0]
    rem = sub(p, prod(affine(a, b), r))
    assert rem[:2] == [0, 0]
    low = abs(r[0])-enclose([0]+r[1:], t)
    assert low > 0
    e = t*enclose(rem[2:], t)/low
    bias = rem[2]*(1 if r[0]>0 else -1)
    tail = enclose([0]+rem[3:], t)
    return a, b, -e if bias<tail else F(0), e if bias>-tail else F(0)


def coset(a, b, s, n, lo, hi):
    """All h within bounds for which a*q+b-h is integral on q=s mod n."""
    r = a*s+b
    d = (a*n).denominator
    for j in range(ceil((lo-r)*d), floor((hi-r)*d)+1):
        h = r+F(j,d)
        k = j*pow((a*n).numerator,-1,d)%d
        yield h, s+k*n, n*d


def visit(L, cutoff, depth, s, n, p=None, r=None, path=(), verbose=False):
    if p is None:
        p, r = [F(1), F(-1)], [F(1)]
    t = F(1,cutoff)
    a, b, el, eu = shape(p,r,t)
    B = cutoff/L-2
    assert a>0 and B>0
    if verbose:
        print('  '*len(path),path[-1:] or 'root',s,n,'slope',1/a,'offset',b,'error',floor(el*10**6),ceil(eu*10**6),'/10^6')
    if len(path)==depth:
        yield ('interior',s,n,path,1/a)
        return
    for end in ([False, True] if len(path)>=2 else [False]):
        f = 2 if end else 1
        lo = B/(f*B+1)-eu
        hi = max(a*L/f,(a*cutoff+b+eu)/(f*B+1))-el
        if not path:
            lo = max(lo,F(2))
        for h, ss, nn in coset(a,b,s,n,lo,hi):
            u = prod(affine(a,b-h),r)
            v = sub(p,u)
            assert v[0]==0
            if not end:
                yield from visit(L,cutoff,depth,ss,nn,u,v[1:],path+(h,),verbose)
            else:
                A,C,EL,EU=shape(u,v[1:],t)
                # Z_2 is within 1/(B+1) of an odd integer, from below.
                for z,sss,nnn in coset(A/2,(C-1)/2,ss,nn,(-EU-1/(B+1))/2,-EL/2):
                    q0 = cutoff+(sss-cutoff)%nnn
                    _,_,ELL,EUU=shape(u,v[1:],F(1,q0))
                    if not -EUU-1/(q0/L-1) <= 2*z <= -ELL:
                        continue
                    yield ('endpoint',sss,nnn,path+(h,2*z),1/a)


if __name__ == '__main__':
    L, lower, depth, par = F(argv[1]), int(argv[2]), int(argv[3]), int(argv[4])
    results=list(visit(L,lower,depth,par,2,verbose='-v' in argv))
    for typ,s,n,path,slope in results[:40]:
        print(typ,s,n,'slope',slope,path)
    print('survivors:',len(results),'endpoints:',sum(z[0]=='endpoint' for z in results))
