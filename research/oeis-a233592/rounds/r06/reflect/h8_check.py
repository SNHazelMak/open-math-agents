# H8 Lemma D(2)/(3) counterexample: k=2, q=4 good case, M=K1*K2, E fundamental automorph
import itertools, sympy as sp
def K(b): return sp.Matrix([[b,b],[1,0]])
M=K(1)*K(2); E=sp.Matrix([[3,4],[2,3]])
EM=E*M
al=(4+sp.sqrt(32))/2
mob=lambda T,x: sp.nsimplify(sp.simplify((T[0,0]*x+T[0,1])/(T[1,0]*x+T[1,1])))
print('M alpha =',sp.simplify(mob(M,al)),' EM alpha =',sp.simplify(mob(EM,al)),' EM=',EM.tolist(),'det',EM.det())
A,B,C,D=EM
print('ineqs: nonneg',min(EM)>=0,'C>=D>=0',C>=D>=0,'A>=B>=0',A>=B>=0,'B/D<A/C',sp.Rational(B,D)<sp.Rational(A,C))
found=[]
for n in range(1,14):
    for pos in range(n):
        w=[1]*n; w[pos]=2
        T=sp.eye(2)
        for b in w: T=T*K(b)
        if T==EM or T==-EM: found.append(w)
print('words of digit product 2 (len<=13) equal to EM:',found)
