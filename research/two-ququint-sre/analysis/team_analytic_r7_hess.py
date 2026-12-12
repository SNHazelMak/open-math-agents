"""Team analytic r7: refine the best local minimiser of V_l0 and inspect its Hessian (floating point)."""
import numpy as np
from analysis.team_analytic_r7_lm import fj, V
from scipy.optimize import least_squares
x=np.load('analysis/team_analytic_r7_lmbest.npy')
r=least_squares(lambda x:fj(x)[0],x,jac=lambda x:fj(x)[1],method='lm',xtol=1e-15,ftol=1e-15,gtol=1e-15,max_nfev=20000)
x=r.x/np.linalg.norm(r.x); print("V refined = %.12e"%V(x))
def grad(x):
    res,J=fj(x); res=res[:-1]; J=J[:-1]
    psi=x[:25]+1j*x[25:]
    return 2*J.T@res
h=1e-6; H=np.zeros((50,50))
for i in range(50):
    e=np.zeros(50); e[i]=h; H[:,i]=(grad(x+e)-grad(x-e))/(2*h)
H=(H+H.T)/2
# restrict to tangent space of the sphere
P=np.eye(50)-np.outer(x,x); ev=np.linalg.eigvalsh(P@H@P)
print("|grad| tangent =",np.linalg.norm(P@grad(x)))
print("Hessian eigenvalues (tangent, sorted):",np.array2string(np.sort(ev),precision=3))
