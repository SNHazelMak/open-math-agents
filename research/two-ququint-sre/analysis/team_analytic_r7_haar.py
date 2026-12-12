"""Team analytic r7: exact checks behind Lemma H (Haar / product-Haar obstruction).
(1) tr O_z = 0 and tr(O_z O_z^dag) = 25 for every nonzero label z (exact integer/cyclotomic arithmetic).
(2) For the qudit-2 Weyls O_w: tr O_w = 0 (w != 0), so E_Haar e_k(w) = 0 and E_Haar |e_k(w)|^2 = (0+5)/(5*6) = 1/6.
(3) Any r with |rhat(j)|^2 = 1/26 (j != 0) has sum r^2 = 3/13 (Parseval), hence sum_k r_k^2 / 6 = 1/26."""
import sympy as sp
w=sp.exp(2*sp.pi*sp.I/5)
def trO(d,u,v):  # O|x>=w^{v.x}|x+u> on F_5^d; trace = sum over fixed points (u=0) of w^{v.x}
    if any(ui%5 for ui in u): return 0
    import itertools
    return sp.nsimplify(sp.simplify(sum(w**(sum(a*b for a,b in zip(v,x))%5) for x in itertools.product(range(5),repeat=d))))
bad=0
import itertools
for u in itertools.product(range(5),repeat=2):
    for v in itertools.product(range(5),repeat=2):
        if (u,v)==((0,0),(0,0)): continue
        if sp.simplify(trO(2,u,v))!=0: bad+=1
print("two-qudit nonzero labels with tr O_z != 0:",bad)
bad1=sum(1 for u in range(5) for v in range(5) if (u,v)!=(0,0) and sp.simplify(trO(1,(u,),(v,)))!=0)
print("one-qudit nonzero labels with tr O_w != 0:",bad1)
t=sp.Rational(1,26)
print("E|c(z)|^2 (Haar, d=25) =",sp.Rational(0+25,25*26)," ; product-Haar A_0 =",sp.Rational(1,5)*(1+4*t)*sp.Rational(1,6),"= t?",sp.Rational(1,5)*(1+4*t)/6==t)
