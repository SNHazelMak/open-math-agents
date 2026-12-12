"""Exact convex-ensemble barrier to all weighted averages of squared cut errors."""
from fractions import Fraction as F
from model import *

def chart(y):
    a,b,c,d=y
    return np.array([a,b,1j*a,c,-c,d,-b,1j*d])

def main():
    ys=[(0,-1+1j,-1-1j,0),(2,-2+1j,1-2j,-2),(2,-1,-1,-2j)]
    ws=[135,729,200]
    cols=[]
    for y in ys:
        v=chart(y); t=coeffs(v)
        assert np.array_equal(sym(t),-1j*t)
        n=int(np.vdot(v,v).real)
        vals=[]
        for c in CUTS:
            s=0
            for a,b in normalizer(c):
                if a or b:
                    q=np.vdot(v,logical(a,b)@v)
                    assert q.imag==0 and q.real==int(q.real)
                    s+=int(q.real)**2
            vals.append(F(s,n*n))
        cols.append(vals)
    print("multiplicity : (squared errors of the three exact vectors)")
    for row,n in Counter(zip(*cols)).items():
        print(n,row)
        assert sum(w*v for w,v in zip(ws,row))/sum(ws)==F(27,133)
    assert (21-F(27,133))**2>12**2*3   # 27/133 < (2 sqrt(3)-3)^2 = 21-12 sqrt(3)
    print("Every ensemble-averaged squared cut error = 27/133 < (2 sqrt(3)-3)^2.")

if __name__=="__main__":
    main()
