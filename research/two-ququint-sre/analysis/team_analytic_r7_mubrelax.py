"""Team analytic r7: classical 6-MUB relaxation of the l0-perp local SIC system (floating point).
Variables: six joint distributions p^l(k,s)=r_k P_k^l(s) (one per stabilizer basis {|k>|l_s>} through l0),
common marginal r, flat Fourier |p^l-hat|^2=1/26 off the origin, |r-hat(j)|^2=1/26, and the per-row pure-state
MUB identity sum_l sum_s P_k^l(s)^2 = 2. The PSD (quantum) consistency of the six MUB distributions is dropped."""
import numpy as np, sys
from scipy.optimize import least_squares
t=1/26; w=np.exp(2j*np.pi/5)
F=w**np.outer(np.arange(5),np.arange(5))
# kernel K[(j,s'),(k,s)] = w^{jk+s's}
K=np.kron(F,F)  # index j*5+s' , k*5+s
sel=[j*5+s for j in range(5) for s in range(1,5)]
Ks=K[sel]
def resjac(y):
    Y=y.reshape(6,25); p=Y**2
    res=[];J=[]
    for l in range(6):
        g=Ks@p[l]; res.append(np.abs(g)**2-t)
        d=2*np.real(np.conj(g)[:,None]*Ks)  # d/dp
        Jl=np.zeros((20,150)); Jl[:,l*25:(l+1)*25]=d*2*Y[l][None,:]; J.append(Jl)
    r=p.reshape(6,5,5).sum(2)  # (l,k)
    # marginals equal to l=0 marginal, and l=0 marginal Fourier |rhat|^2=t
    for l in range(1,6):
        res.append(r[l]-r[0]); Jl=np.zeros((5,150))
        for k in range(5):
            Jl[k,l*25+k*5:l*25+k*5+5]=2*Y[l,k*5:k*5+5]; Jl[k,k*5:k*5+5]=-2*Y[0,k*5:k*5+5]
        J.append(Jl)
    res.append(np.array([r[0].sum()-1])); Jl=np.zeros((1,150)); Jl[0,:25]=2*Y[0]; J.append(Jl)
    g=F[1:]@r[0]; res.append(np.abs(g)**2-t)
    Jl=np.zeros((4,150))
    for k in range(5): Jl[:,k*5:k*5+5]=(2*np.real(np.conj(g)*F[1:,k]))[:,None]*2*Y[0,k*5:k*5+5][None,:]
    J.append(Jl)
    pur=(p.reshape(6,5,5)**2).sum(2).sum(0)-2*r[0]**2
    res.append(pur); Jl=np.zeros((5,150))
    for k in range(5):
        for l in range(6): Jl[k,l*25+k*5:l*25+k*5+5]=2*p[l,k*5:k*5+5]*2*Y[l,k*5:k*5+5]
        Jl[k,k*5:k*5+5]-=4*r[0,k]*2*Y[0,k*5:k*5+5]
    J.append(Jl)
    return np.concatenate(res),np.vstack(J)
rng=np.random.default_rng(1); best=9
for s in range(10):
    R=least_squares(lambda y:resjac(y)[0],rng.random(150)*0.2,jac=lambda y:resjac(y)[1],method='trf',max_nfev=3000,xtol=1e-15,ftol=1e-15,gtol=1e-15)
    v=(R.fun**2).sum(); best=min(best,v); print(s,v,flush=True)
print('best',best)

