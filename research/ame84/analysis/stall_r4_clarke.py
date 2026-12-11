"""Stall review r4: first-order minimax (Clarke) stationarity of saved (8,4) states.
For f_c = err_c^2 = D tr(rho_c^2) - 1, gradient G_c on the sphere; min_{lambda in simplex(active)} ||sum lambda G_c||
= best first-order decrease rate of max_c f_c over unit tangent directions (LP duality)."""
import sys, time, numpy as np
from scipy.optimize import minimize
sys.path.insert(0, ".")
from engine.core import Problem
P = Problem(8, 4); D = P.D
def grads(psi):
    psi = psi/np.linalg.norm(psi); G=[]; f=[]
    for cut in P.cuts:
        M = P.flatten(psi, cut); R = M@M.conj().T
        f.append(D*np.vdot(R,R).real - 1)
        g = (4*D*P.unflatten(R@M, cut)).ravel()
        g = g - np.vdot(psi.ravel(), g).real*psi.ravel()
        G.append(g)
    return np.array(f), np.array(G)
def minnorm(K):
    m=len(K); x0=np.ones(m)/m
    r=minimize(lambda l: l@K@l, x0, jac=lambda l: 2*K@l, bounds=[(0,1)]*m,
               constraints=[{"type":"eq","fun":lambda l: l.sum()-1}], method="SLSQP", options={"ftol":1e-14,"maxiter":500})
    return np.sqrt(max(r.fun,0)), r.x
if __name__ == '__main__':
    t0=time.time()
    for name in ["runs/20261209-230439_r4s2/state_n8_d4_s0.npy","runs/20261209-230439_r4s2/state_n8_d4_s1.npy","runs/20261209-220306_r3s2/state_n8_d4_s1.npy","runs/20261209-213511_r2s1/state_n8_d4_s1.npy"]:
        psi=np.load(name); f,G=grads(psi); e=np.sqrt(np.maximum(f,0)/1.0)
        err = P.cut_errors(psi)
        K = (G.conj()@G.T).real; gn=np.sqrt(np.diag(K))
        print(name, "max_err %.5f"%err.max(), "|G_c| median %.3f"%np.median(gn))
        for delta in [0.0,0.005,0.02,0.05,1.0]:
            A=np.where(err>=err.max()-delta-1e-12)[0]
            q,lam=minnorm(K[np.ix_(A,A)])
            # rate of decrease of max f per unit step; convert to max_err rate: d err = d f /(2 err)
            print("  delta %.3f |A|=%2d  minnorm %.4g  rel %.3g  -> d(max_err)/ds >= -%.3g"%(delta,len(A),q,q/np.median(gn[A]),q/(2*err.max())))
    print("time %.1fs"%(time.time()-t0))
