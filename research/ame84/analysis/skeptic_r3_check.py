import itertools, numpy as np, mpmath as mp
R='runs/'
def rdm_err(psi, n, d, S):
    # independent: reduced density matrix by einsum over complement, error ||d^k rho - I||_F/sqrt(d^k)
    psi = psi/np.linalg.norm(psi)
    letters='abcdefghijklmnop'; up='ABCDEFGHIJKLMNOP'
    a=''.join(letters[i] for i in range(n))
    b=''.join(up[i] if i in S else letters[i] for i in range(n))
    out=''.join(letters[i] for i in S)+''.join(up[i] for i in S)
    rho=np.einsum(f'{a},{b}->{out}',psi,psi.conj())
    D=d**len(S); rho=rho.reshape(D,D)
    return np.linalg.norm(D*rho-np.eye(D))/np.sqrt(D), rho
def allerr(psi,n,d):
    k=n//2
    cuts=[c for c in itertools.combinations(range(n),k) if (n%2 or 0 in c)]
    return np.array([rdm_err(psi,n,d,list(c))[0] for c in cuts])
for f in ['220306_r3s2/state_n8_d4_s1','220306_r3s2/state_n8_d4_s0','221936_r3s1/state_n8_d4_s1','213511_r2s1/state_n8_d4_s1','204341_r1s3/state_n8_d4_s0']:
    psi=np.load(R+'20261209-'+f+'.npy'); e=allerr(psi,8,4)
    print(f, 'norm',abs(np.linalg.norm(psi)-1), 'max %.9f mean %.6f A4proxy(2sum e^2) %.4f'%(e.max(),e.mean(),2*(e**2).sum()), 'sorted head', np.round(np.sort(e)[-4:],6), 'n<1e-3', (e<1e-3).sum())
for f in ['221939_r3s3_calibrate/state_n4_d6_s0','223659_r3s3_calibrate/state_n4_d6_s1']:
    psi=np.load(R+'20261209-'+f+'.npy'); e=allerr(psi,4,6)
    print(f,'errs',e,'sin(pi/36)',np.sin(np.pi/36),'A4proxy',2*(e**2).sum(),4*np.sin(np.pi/36)**2)
    # mpmath recompute of the worst cut at 40 digits
    mp.mp.dps=40
    psi=psi/np.linalg.norm(psi)
    for S in ([0,1],[0,2],[0,3]):
        M=mp.matrix(36,36)
        P=np.transpose(psi,S+[j for j in range(4) if j not in S]).reshape(36,36)
        Pm=mp.matrix([[mp.mpc(complex(x)) for x in row] for row in P])
        nrm=mp.sqrt(sum(abs(x)**2 for x in Pm))
        Pm=Pm/nrm
        G=36*(Pm*Pm.H)-mp.eye(36)
        err=mp.sqrt(sum(abs(x)**2 for x in G))/6
        print('  mp cut',S, mp.nstr(err,15))
    sv=np.linalg.svd(np.transpose(psi,[0,1,2,3]).reshape(36,36),compute_uv=False)*6
    print('  sv^2 cut01 unique', np.unique(np.round(sv**2,6)))
