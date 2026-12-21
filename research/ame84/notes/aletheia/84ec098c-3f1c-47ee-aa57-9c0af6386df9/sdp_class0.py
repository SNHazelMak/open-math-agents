"""Numerical solve (discovery only) of the Gamma-invariant class-0 two-copy relaxation with given class sums.
minimise t  s.t.  V-blocks + t I >= 0, U-blocks + t I >= 0, DNN, |u|<=v, diag U = diag V, symmetry, readouts."""
import numpy as np, pickle, time, sys
import cvxpy as cp, scipy.sparse as sps
import invariant as inv
NK=8192; SC=float(NK)**2
def build_problem(O,B,RC,targets,char_reps,use_U=True,use_coupling=True,use_dnn=True):
    n=O.n; T=np.array(O.otype)
    hasA=((T=='C')|(T=='R')); hasB=((T=='C')|(T=='I'))
    rep=np.array([r for r,_ in O.orep]); l0=np.array([l for _,l in O.orep])
    tid,ts,tf=O.lookup(l0,rep)
    diag=rep==l0
    v=cp.Variable(n); a=cp.Variable(n); b=cp.Variable(n); t=cp.Variable()
    cons=[v==v[tid]]
    if use_dnn: cons.append(v>=0)
    for kind in ('L','G'):
        ids,coef=RC[kind]; cons.append((coef/SC)@v==targets[kind])
    blocks=[]
    for j in char_reps:
        bb=B['blocksV'][j]; m=len(bb)
        if m==0: continue
        E=cp.reshape(B['BV'][B['offV'][j]:B['offV'][j]+m*m]@v,(m,m),order='C')
        blocks.append((E+E.T)/2+t*np.eye(m)>>0)
    if use_U:
        cons+=[a[~hasA]==0,b[~hasB]==0]
        # Hermitian: U[l0,r] = sign*(a' + i*phi*b') must equal a - i b
        ph=np.where(tf,-1.0,1.0)
        cons+=[cp.multiply(ts.astype(float),a[tid])==a, cp.multiply(ts*ph,b[tid])==-b]
        cons+=[a[diag]==v[diag], b[diag]==0]
        if use_coupling:
            off=np.flatnonzero(~diag)
            cons.append(cp.SOC(v[off],cp.vstack([a[off],b[off]]),axis=0))
        for kind in ('BG','BL'):
            ids,coef=RC[kind]; cons.append((coef/SC)@a==targets[kind])
        for j in char_reps:
            bb=B['blocksU'][j]; m=len(bb)
            if m==0: continue
            sl=slice(B['offU'][j],B['offU'][j]+m*m)
            R=cp.reshape(B['BUr'][sl]@a,(m,m),order='C'); I=cp.reshape(B['BUi'][sl]@b,(m,m),order='C')
            R=(R+R.T)/2; I=(I-I.T)/2
            blocks.append(cp.bmat([[R,-I],[I,R]])+t*np.eye(2*m)>>0)
    prob=cp.Problem(cp.Minimize(t),cons+blocks+[t>=-1])
    return prob,(v,a,b,t)
def witness_targets(RC):
    w=np.load('witness_class0_float.npz'); C=np.load('label_classes.npz')
    tab={'L':w['aL'],'G':w['aG'],'BG':w['bG'],'BL':w['bL']}
    return {k:np.array([tab[k][C[k]==c].sum() for c in RC[k][0]]) for k in tab}
if __name__=='__main__':
    t0=time.time(); O=inv.Orbitals()
    B=pickle.load(open('blocks.pkl','rb')); RC=pickle.load(open('readout_coeffs.pkl','rb'))
    CC=pickle.load(open('char_classes.pkl','rb'))['classes']
    mode=sys.argv[1] if len(sys.argv)>1 else 'full'
    tg=witness_targets(RC)
    reps=sorted(CC)
    prob,(v,a,b,t)=build_problem(O,B,RC,tg,reps,use_U=(mode!='Vonly'),use_coupling=(mode not in('nocouple','Vonly')))
    print('built',time.time()-t0,flush=True)
    prob.solve(solver=cp.SCS,verbose=True,eps_abs=1e-7,eps_rel=1e-7,max_iters=int(sys.argv[2]) if len(sys.argv)>2 else 20000)
    print(mode,'status',prob.status,'t*',t.value,'time',time.time()-t0,flush=True)
    np.savez(f'sdp_{mode}_primal.npz',v=v.value,a=a.value,b=b.value,t=t.value)
