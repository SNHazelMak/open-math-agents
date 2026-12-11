"""Stall review r4: quick eps-active min-norm (Clarke/bundle-type) minimax descent probe from saved states.
Diagnostic only (not a strategy): tests whether the saved points are minimax-stationary. 1 BLAS thread."""
import sys, time, numpy as np
sys.path.insert(0, "."); sys.path.insert(0, "analysis")
from stall_r4_clarke import grads, minnorm, P
def probe(name, tmax):
    psi=np.load(name).ravel(); psi/=np.linalg.norm(psi); t0=time.time()
    e0=P.cut_errors(psi.reshape(P.shape)).max(); s=0.05; delta=0.03; it=0; best=e0
    while time.time()-t0<tmax:
        f,G=grads(psi.reshape(P.shape)); err=np.sqrt(np.maximum(f,0)); m=err.max()
        A=np.where(err>=m-delta)[0]; K=(G[A].conj()@G[A].T).real
        q,lam=minnorm(K); d=-(lam@G[A]); nd=np.linalg.norm(d)
        ok=False
        for _ in range(12):
            x=psi+s*d/nd; x/=np.linalg.norm(x)
            mm=P.cut_errors(x.reshape(P.shape)).max()
            if mm<m-1e-3*s*q/(2*m): ok=True; break
            s*=0.5
        if ok: psi=x; best=mm; s=min(2*s,0.2)
        else: delta*=0.5; s=0.02
        it+=1
        if it%10==0: print(f"  it {it} t {time.time()-t0:.0f}s max_err {best:.5f} |A| {len(A)} minnorm {q:.3g} delta {delta:.3g}",flush=True)
    print(name, f"start {e0:.5f} -> {best:.5f} in {it} its, {time.time()-t0:.0f}s")
    return psi
if __name__=="__main__":
    for nm,tm in [("runs/20261209-230439_r4s2/state_n8_d4_s1.npy",70),("runs/20261209-230439_r4s2/state_n8_d4_s0.npy",50),("runs/20261209-213511_r2s1/state_n8_d4_s1.npy",40)]:
        probe(nm,tm)
