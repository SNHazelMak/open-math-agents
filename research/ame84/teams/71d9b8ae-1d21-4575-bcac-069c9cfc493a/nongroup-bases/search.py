import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[key] = "4"

import argparse
import itertools as it
import json
from pathlib import Path
import sys
import time

import numpy as np
from scipy.optimize import minimize
from scipy.special import logsumexp

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from engine.core import Problem

P = Problem(8, 4)
I, J = np.triu_indices(8, 1)
BITS = np.array(list(it.product(range(2), repeat=8)), dtype=np.int16)
FOUR = BITS[:16, 4:]
POW = 1 << np.arange(7, -1, -1)
HALF = np.pi / 2
START = time.monotonic()


def log(**kw):
    with (HERE / "progress.jsonl").open("a", encoding="utf8") as f:
        print(json.dumps(dict(seconds=round(time.monotonic()-START, 3), **kw)), file=f)


def audit(state):
    ref = np.load(ROOT / "evo" / "best_state.npy")
    def spectra(s):
        return np.array(sorted(tuple(np.linalg.svd(P.flatten(s, c), compute_uv=False))
                               for c in P.cuts))
    a, b = spectra(state), spectra(ref)
    from scipy.optimize import linear_sum_assignment
    costs = np.max(abs(a[:, None] - b[None]), axis=2)
    diff = float(costs[linear_sum_assignment(costs)].max())
    fid = float(abs(np.vdot(state, ref))**2)
    log(audit="same ray" if fid > 1-1e-10 else
        ("spectra exclude LU+permutation" if (costs.min(1).max() > 1e-6 or
                                               costs.min(0).max() > 1e-6) else "unresolved"),
        matched_spectra_gap=diff, fidelity=fid)


def score(s, kind, **meta):
    global best
    s = np.ascontiguousarray(s.reshape(P.shape), dtype=complex)
    s /= np.linalg.norm(s)
    e = P.metrics(s)["max_err"]
    if e < best:
        tmp = HERE / "pending.npy"
        np.save(tmp, s)
        os.replace(tmp, HERE / "best_state.npy")
        best = e
        log(record=e, kind=kind, **meta)
    if abs(e - (2*np.sqrt(3)-3)) < 1e-8:
        audit(s)
    return e


def squares():
    rows = list(it.permutations(range(4)))
    for r in it.product(*[[p for p in rows if p[0] == i] for i in range(1, 4)]):
        l = np.array([(0, 1, 2, 3), *r])
        if np.all(np.sort(l, axis=0) == np.arange(4)[:, None]):
            yield l


def basis(l, t):
    q = np.arange(4)
    z, h = q % 2, q // 2
    H = (-1.)**(np.outer(z, h)+np.outer(h, z)) * np.exp(1j*t*np.outer(z, z))
    return (np.eye(4)[l].transpose(0, 2, 1)[:, None] * H[None, :, None, :]).reshape(16,4,4)


def compatibility(u):
    products = u[:, None] @ u[None, :]
    reverse = products.swapaxes(0, 1)
    scalar = (products*reverse.conj()).sum((2, 3))/4
    return np.max(abs(products - scalar[..., None, None]*reverse), axis=(2, 3)) < 1e-10


def commuting(l, angles, graph):
    if not np.array_equal(l[2], np.arange(4)^2):
        order = next(p for p in it.permutations((1,2,3)) if l[p[1],p[1]] == 0)
        p = np.array((0, *order))
        l = np.argsort(p)[l[np.ix_(p,p)]]
    # The even translation is xor 2. Both odd translations toggle the low bit.
    # X_even Z_low and X_odd D_1 commute; their joint eigenspaces are lines.
    # Neighbor Z_low factors are implemented by conjugating with binary CZ.
    s = np.ones(1, complex)
    for t in angles:
        u = basis(l, t)
        a, b = u[10], u[5]
        assert np.allclose(a@b, b@a)
        v = np.array([[1, 0], [0, 1], [1, 0], [0, -1]], complex)/np.sqrt(2)
        w = v @ np.linalg.eig(v.conj().T@b@v)[1][:, 0]
        assert np.linalg.norm(b@w - np.vdot(w, b@w)*w) < 1e-9
        s = np.kron(s, w)
    return s.reshape(P.shape) * lift((-1.)**((BITS[:, I]*BITS[:, J])@graph))


def lift(v):
    return v.reshape((1, 2)*8).repeat(2, 0).repeat(2, 2).repeat(2, 4).repeat(
        2, 6).repeat(2, 8).repeat(2, 10).repeat(2, 12).repeat(2, 14).reshape(P.shape)


def sweep(rng):
    for k, l in enumerate(squares()):
        u = basis(l, .37)
        assert np.allclose(u.reshape(16,-1) @ u.reshape(16,-1).conj().T, 4*np.eye(16))
        # Check projective closure, not just whether the shifts form a group.
        def closed(u):
            prod = (u[:, None] @ u[None, :]).reshape(-1, 16)
            return bool(np.all(abs(prod @ u.reshape(16,16).conj().T).max(1) > 4-1e-10))
        assert not closed(u)
        table = {}
        for center in range(4):
            for delta in (0., *np.geomspace(1e-6, .04, 16)):
                for sign in (1, -1):
                    t = (HALF*center + sign*delta) % (2*np.pi)
                    c = compatibility(basis(l, t))
                    table.setdefault(str((int(c.sum()), int(np.linalg.matrix_rank(c)))), []).append(float(t))
        g = rng.integers(2, size=28)
        err = []
        for t in (0., HALF, 1e-5, HALF-.0001, .61):
            angles = t*np.ones(8) if t in (0., HALF) else t+rng.uniform(-.4,.4,8)*min(.5, abs(t-HALF), t)
            err.append(score(commuting(l, angles, g), "joint", square=k, t=t))
        log(square=k, closure=[closed(basis(l,t)) for t in (0., HALF, .37)],
            compatibility={key: [len(val), val[0]] for key,val in table.items()}, joint=err)


def seed_graph(rng):
    # GF(4) cross determinants in characteristic two, all 24 terms positive.
    left, right = np.array(P.cuts).transpose(1, 0, 2)
    perm = np.array(list(it.permutations(range(4))))
    mul = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], dtype=np.uint8)
    pop = rng.integers(4, size=(128,28), dtype=np.uint8)
    for _ in range(120):
        mat = np.zeros((len(pop),8,8), np.uint8)
        mat[:,I,J] = mat[:,J,I] = pop
        v = 1
        for j in range(4):
            v = mul[v, mat[:, left[:,j,None], right[:,perm[:,j]]]]
        loss = (np.bitwise_xor.reduce(v, axis=2) == 0).sum(1)
        if loss.min() <= 1:
            break
        pop = np.repeat(pop[np.argsort(loss)[:8]], 16, axis=0)
        for start in (1, 7, 12):
            idx = np.flatnonzero(np.arange(128)%16 >= start)
            pop[idx,rng.integers(28,size=len(idx))] ^= rng.integers(1,4,size=len(idx),dtype=np.uint8)
    w = mat[loss.argmin()]
    trace = np.array([0,0,1,1])
    return trace[mul[w[:,:,None,None], [[3,2],[2,1]]]], int(loss.min())


def split(B, C):
    # Group rows x by the character x C restricted to ker B, and solve
    # (x-x0) C = u B by a tiny lookup in the row space.
    images = (FOUR @ B % 2) @ POW[4:]
    targets = (FOUR @ C % 2) @ POW[4:]
    coset = np.bitwise_xor(targets[:, None], images).min(1)
    _, idx, sizes = np.unique(coset, return_inverse=True, return_counts=True)
    groups = np.argsort(idx).reshape(-1,sizes[0])
    inverse = np.zeros(16, int)
    inverse[images] = np.arange(16)
    return groups, FOUR[inverse[targets ^ coset]], int(np.unique(images).size)


def blocks(a):
    batch = {}
    for k,(s,t) in enumerate(P.cuts):
        ll, lh, hl, hh = a[np.ix_(s,t)].transpose(2,3,0,1).reshape(4,4,4)
        rows, u, bell = split(hh, lh)
        cols, _, _ = split(hh.T, hl.T)
        sign = (-1.)**(((FOUR@ll + u@hl) @ FOUR.T)%2)
        x,y = np.broadcast_arrays(rows[:,None,:,None], cols[None,:,None,:])
        key = (rows.shape[1],cols.shape[1])
        ids = FOUR@POW[s], FOUR@POW[t]
        batch.setdefault(key, []).append((k, (ids[0][x]+ids[1][y]).reshape(-1,*key),
                                          sign[x,y].reshape(-1,*key), bell))
    return [(np.array(k),np.array(idx),np.array(sgn),1/(256*np.array(b)))
            for k,idx,sgn,b in map(lambda v:zip(*v),batch.values())]


def loss(z, batches, beta):
    f = np.empty(35)
    grads = []
    for k,idx,sign,scale in batches:
        m = z[idx]*sign
        rho = m @ m.conj().swapaxes(-1,-2)
        f[k] = np.einsum("ijkl,ijkl->i",rho,rho.conj()).real*scale-1
        grads.append((k,idx,sign*(rho@m),scale))
    value = logsumexp(beta*f)/beta
    weights = 4*np.exp(beta*(f-value))
    g = np.zeros(256, complex)
    for k,idx,grad,scale in grads:
        v = (grad*(weights[k]*scale)[:,None,None,None]).ravel()
        g.real += np.bincount(idx.ravel(),v.real,minlength=256)
        g.imag += np.bincount(idx.ravel(),v.imag,minlength=256)
    return value, g


def full(a,z):
    coords = np.indices(P.shape,dtype=np.int16).reshape(8,-1)
    v = np.stack((coords%2,coords//2),axis=1).reshape(16,-1)
    m = a.transpose(0,2,1,3).reshape(16,16).astype(np.int16)
    return ((-1.)**(((np.triu(m,1)@v)*v).sum(0)%2)*z[POW@(coords%2)]/256).reshape(P.shape)


def frame(rng, trial, base):
    gl = np.array([m for m in np.ndindex(2,2,2,2) if m[0]*m[3]!=m[1]*m[2]]).reshape(-1,2,2)
    trans = gl[rng.integers(6,size=8)]
    a = trans[:,None].swapaxes(-1,-2) @ base @ trans[None,:] % 2
    for _ in range(trial%4):
        edge = rng.integers(28)
        i,j = I[edge],J[edge]
        a[i,j] = gl[rng.integers(6)]
        a[j,i] = a[i,j].T
    return a


def search(rng, trial, base):
    # A dependence among the four high-bit rows on either side fixes a
    # nontrivial local Pauli, even after arbitrary low-bit amplitude release.
    sides = np.array(P.cuts).reshape(-1,4)
    other = sides[np.arange(70)^1]
    for attempt in range(128):
        a = frame(rng,trial if attempt < 80 else 0,base)
        if trial < 9:  # Preserve the unscreened dry-run controls.
            break
        high = a[sides[:,:,None],other[:,None,:],1,:].reshape(70,4,8)
        words = high @ POW
        if not np.any(np.bitwise_xor.reduce(FOUR[1:,None,:]*words,axis=-1)==0):
            break
    else:
        log(skipped=trial,reason="high dependence")
        return
    batches = blocks(a)
    # In these frames only hh=0, lh=hl=1 edges admit the continuous H tilt.
    mask = (a[I,J,1,1]==0)&(a[I,J,0,1]==1)&(a[I,J,1,0]==1)
    i,j = I[mask],J[mask]
    if not len(i):
        return
    features = (BITS[:,i]*BITS[:,j]).astype(float)
    if trial%3 == 0:
        features = features @ (np.eye(8)[i]+np.eye(8)[j])
    theta = rng.uniform(.03, 2*np.pi-.03,features.shape[1])
    def graph(x):
        z = np.exp(1j*(features@x))
        val,g = loss(z,batches,beta)
        return val, features.T@(z.conj()*g).imag
    def release(x):
        v = x.view(complex)
        n = np.linalg.norm(v)/16
        z = v/n
        val,g = loss(z,batches,beta)
        return val, ((g-z*np.vdot(z,g).real/256)/n).view(float)
    def optimize(fun,x,n):
        return minimize(fun,x,jac=True,method="L-BFGS-B",
                        options=dict(maxiter=n,ftol=1e-12,maxcor=8)).x
    if trial == 0:
        control = score(full(a,np.ones(256)), "graph control")
        log(control=control)
        beta = 9
        d = rng.normal(size=len(theta))
        num = (graph(theta+d*1e-6)[0]-graph(theta-d*1e-6)[0])/2e-6
        assert abs(num-graph(theta)[1]@d)<1e-5
        z = rng.normal(size=256)+1j*rng.normal(size=256)
        z *= 16/np.linalg.norm(z)
        check = score(full(a,z), "block check")
        assert abs(loss(z,batches,1e10)[0]-check**2)<1e-8
    for beta in (8, 128, 2048):
        theta = optimize(graph,theta,45)
    angles = (np.eye(8)[i]+np.eye(8)[j])@theta if trial%3==0 else theta
    group = np.max(abs(np.sin(2*angles)))<1e-6
    z = np.exp(1j*(features@theta))
    e = score(full(a,z), "graph control" if group else "graph", trial=trial)
    z += rng.uniform(.04,.55)*(rng.normal(size=256)+1j*rng.normal(size=256))
    errors = []
    for beta,n in ((6,80),(40,100),(400,140),(5000,180)):
        z = optimize(release,z.view(float),n).view(complex)
        z *= 16/np.linalg.norm(z)
        errors.append(score(full(a,z),"released",trial=trial,beta=beta))
    log(trial=trial, edges=len(i), graph=e, group_limit=bool(group), released=errors,best=best)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed",type=int,default=8408)
    parser.add_argument("--seconds",type=float,default=7200)
    args = parser.parse_args()
    best = np.inf
    if (HERE / "best_state.npy").exists() and (HERE / "progress.jsonl").exists():
        with (HERE / "progress.jsonl").open(encoding="utf8") as history:
            for line in history:
                if line.endswith("\n"):
                    best = min(best, json.loads(line).get("record", np.inf))
    rng = np.random.default_rng(args.seed)
    log(start=vars(args))
    sweep(rng)
    for trial in it.count():
        if time.monotonic()-START >= args.seconds:
            break
        if trial%16 == 0:
            base, defects = seed_graph(rng)
            log(trial=trial, deficient_GF4_cuts=defects)
        search(rng,trial,base)
    log(done=trial,best=best)
