"""Exact sum-of-squares lower bound on the full four-dimensional encoded T=-i sector."""
from barrier import chart
from stationary import *
def main():
    Q=np.array([chart(y) for y in np.eye(4)]).T
    U=[]
    for y in np.eye(8):
        x=sym(coeffs(y)); w=x[REPS]
        assert np.array_equal(x,coeffs(w))
        U.append(w)
    U=np.array(U).T
    assert np.array_equal(U@Q,-1j*Q) and np.array_equal(Q.conj().T@Q,2*np.eye(4))
    assert np.array_equal(U@U,-np.eye(8)) and U.trace()==0
    t=sp.symbols('r:4')+sp.symbols('s:4')
    r=sp.Matrix(t)
    def expectation(m):
        real=np.block([[m.real,-m.imag],[m.imag,m.real]])
        M=sp.Matrix(np.rint(2*real).astype(int))/2
        assert np.array_equal(2*real,np.rint(2*real))
        return (r.T*M*r)[0].expand()
    energies={}
    for c in CUTS:
        num=sp.expand(sum(expectation(Q.conj().T@logical(a,b)@Q/2)**2 for a,b in normalizer(c) if a or b))
        energies[c]=num
    A=energies[0,1,2,3];B=energies[0,1,2,6];C=energies[0,1,2,7]
    assert len(set(energies.values()))==3
    p=[t[j]**2+t[j+4]**2 for j in range(4)]
    e=p[0]+p[3];o=p[1]+p[2]
    X=2*(t[0]*t[3]+t[4]*t[7]);Y=2*(t[1]*t[2]+t[5]*t[6])
    I=np.eye(2);px=np.array([[0,1],[1,0]]);py=np.array([[0,-1j],[1j,0]]);pz=np.diag([1,-1])
    S=expectation(np.kron(I,px)-np.kron(py,pz))
    T=expectation(np.kron(px,I)-np.kron(pz,py))
    assert sp.expand(A+B-2*e*o-(X-Y)**2-(p[0]-p[3])**2-(p[1]-p[2])**2-(S**2+T**2)/2)==0
    assert sp.expand(C-(e-o)**2-2*(p[0]-p[3])**2-2*(p[1]-p[2])**2)==0
    print("Exact four-dimensional encoded eigensector: A+B >= 2 e o; C >= (e-o)^2; max squared error >= 1/5.")

if __name__=="__main__":main()
