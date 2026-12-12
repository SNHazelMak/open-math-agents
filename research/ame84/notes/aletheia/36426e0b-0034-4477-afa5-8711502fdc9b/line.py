"""Symbolic calculation for the whole complex projective line, not just real u."""
from stationary import *
def main():
    x,y=sp.symbols('x y',real=True)
    def r(v):return np.r_[v.real,v.imag].astype(int)
    t=sp.Matrix(r(V0))+x*sp.Matrix(r(V1))+y*sp.Matrix(r(1j*V1))
    h=x*x+x+y*y
    assert sp.expand(t.dot(t)-8*(1+h))==0
    counts=Counter()
    for c in CUTS:
        num=sp.expand(sum((t.T*sp.Matrix(m)*t)[0]**2 for m in cut_data(c)))
        if sp.expand(num-64*(h*h+2*y*y))==0:counts['A']+=1
        else:
            assert sp.expand(num-48*(1+4*y*y))==0
            counts['B']+=1
    print("exact complex line counts",counts)
if __name__=="__main__":main()
