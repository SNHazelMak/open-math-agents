"""Independent direct-amplitude check of the literal twist and marginal spectra."""
from itertools import combinations
from solve import CASES, CODE, HERE, OUT, Q, json, np, paulis, tv


def local():
    p = np.zeros((16,4,4), complex)
    for i in range(16):
        x,z = i & 3,i >> 2
        for n in range(4):
            p[i,n^x,n] = 1j**((x&z).bit_count()) * (-1)**((n&z).bit_count())
    return p


def unitary(f, s, p):
    mats = [j*p[i] for i,j in zip(f,s)]
    vals, vecs = np.linalg.eigh((np.eye(4)+mats[4])@(np.eye(4)+mats[8])/4)
    vacuum = vecs[:, -1]
    U = np.column_stack([vacuum,mats[1]@vacuum,mats[2]@vacuum,mats[1]@mats[2]@vacuum])
    assert max(abs(U@p[i]@U.conj().T-mats[i]).max() for i in range(16)) < 1e-13
    return U


def main():
    data = json.loads(OUT.read_text())
    chart = data["chart"]
    assert chart["graph_code"] == CODE
    bs = chart["shift_basis"]
    v = chart["twist"][4]
    q = np.frombuffer(tv.graph_phases(tv.matrix(CODE)), np.uint8)
    n = np.arange(65536)
    parity = np.array([i.bit_count() & 1 for i in n.tolist()])
    U = [unitary(f,s,local()) for f,s in zip(chart["graph_to_physical_frames"],chart["generator_lift_sign_tables"])]
    B = np.empty((65536,8), complex)
    for k in range(8):
        t = v
        for j in range(3):
            if k>>j & 1:
                t ^= bs[j]
        a = ((-1.)**(parity[n&t]^q)).reshape((4,)*8, order="F")/256
        for j in range(8):
            a = np.moveaxis(np.tensordot(U[j//4],a,axes=(1,j)),0,j)
        B[:,k] = a.flatten(order="F")
    turn = tv.pi(n)
    resid = abs(B*(-1.)**parity[turn&0x0202,None]+1j*B[turn]).max()
    ortho = abs(B.conj().T@B-np.eye(8)).max()
    assert max(resid,ortho) < 1e-13
    print("full 65536 x 8 isometry; twist and orthonormality max residuals",resid,ortho)
    # One component of the hard24-H ensemble. Eigenvalue signs within the
    # same stabilizer basis do not change any squared Pauli expectation.
    g = data["solutions"]["hard24-H"]["atoms"][0][0]
    sub, gens = {0}, []
    for j in g:
        if j not in sub:
            sub |= {j^i for i in sub}
            gens.append(j)
    P = paulis()
    disc,vecs = np.linalg.eigh(sum(P[j] for j in gens))
    assert len(gens)==3 and abs(disc[-1]-3)<1e-13
    psi = (B@vecs[:,-1]).reshape((4,)*8, order="F")
    worst = 0.
    errors = []
    for k in (1,2,3,4):
        for S in combinations(range(8),k):
            if k==4 and 0 not in S:
                continue
            M = psi.transpose(S+tuple(i for i in range(8) if i not in S)).reshape(4**k,-1)
            rho = M@M.conj().T
            if k<4:
                lam = np.linalg.eigvalsh(rho)
                worst = max(worst, np.linalg.norm(lam*(lam-4.**-k)))
            else:
                errors.append(float(4**k*np.linalg.norm(rho-np.eye(4**k)/4**k)**2))
    assert worst<1e-13 and sorted(round(e) for e in errors)==[0]*31+[3]*4
    print("large-cut unscaled projector Frobenius residual max via direct Schmidt spectra",worst)
    print("35 balanced direct squared defects (rounded)",sorted(round(e) for e in errors))


if __name__=="__main__":
    main()
