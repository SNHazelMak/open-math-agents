import time

T = time.monotonic
start = T()
import os
import sys
import itertools
import json
from pathlib import Path

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
            "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[key] = "4"
out = Path(__file__).resolve().parent
root = out.parents[2]
sys.path.insert(0, str(root))
seconds = min(5400, int(sys.argv[1]))
dry = seconds <= 60
prefix = "dry_" if dry else ""
deadline = start + seconds
import numpy as np
from scipy.optimize import minimize
from engine.core import Problem
from strategies.r4s2 import _Graph
from strategies.r5s1 import _NEAR_GRAPHS

P = Problem(8, 4)
graph = _Graph(P, "field", 4)
rng = np.random.default_rng(31007)
I = np.eye(256)
unit = np.eye(64)
stats = dict(import_s=T()-start, endpoints=[], best=10., evaluations=0)
next_save = start + 115


def log(event, **data):
    with (out / (prefix+"progress.jsonl")).open("a") as f:
        print(json.dumps(dict(t=T()-start, event=event, **data)), file=f)


def save(name, state):
    dest = out / name
    temp = dest.with_suffix(".tmp")
    with temp.open("wb") as f:
        np.save(f, state)
    os.replace(temp, dest)


def checkpoint():
    global next_save
    stats["elapsed"] = T()-start
    dest = out / (prefix+"summary.json")
    temp = dest.with_suffix(".tmp")
    temp.write_text(json.dumps(stats, indent=2))
    os.replace(temp, dest)
    log("checkpoint", best=stats["best"], evaluations=stats["evaluations"])
    next_save = T()+115


def score(state, label):
    state = state / np.linalg.norm(state)
    err = P.metrics(state)["max_err"]
    if err < stats["best"]:
        stats.update(best=err, winner=label)
        save("best_state.npy", state)
        if err < 2*np.sqrt(3)-3-1e-9:
            save(f"below_incumbent_{time.time_ns()}.npy", state)
        if err < 1e-10:
            worst = 0.
            for c in itertools.combinations(range(8), 4):
                axes = list(range(8))
                other = [i+8 if i in c else i for i in axes]
                rho = np.einsum(state, axes, state.conj(), other,
                                list(c)+[i+8 for i in c], optimize=True)
                worst = max(worst, np.linalg.norm(256*rho.reshape(256,256)-I)/16)
            log("independent70", residual=worst)
            if worst < 1e-10:
                save("ame_candidate.npy", state)
        log("best", label=label, max_err=err)
    return err


def frame(edges, b, line):
    # Enumerate X labels whose Z labels vanish off B, then select a projective line.
    a = graph.adjacency(np.array([edges]))[0]
    mul = np.asarray(graph.fields[0].mul_t)
    x = np.zeros((1024,8), int)
    x[:,b] = np.indices((4,)*5).reshape(5,-1).T
    z = np.bitwise_xor.reduce(mul[x[:,:,None], a], axis=1)
    valid = np.flatnonzero(~z[:,5:].any(1))
    assert len(valid) == 16
    lines = [i for i in valid[1:] if x[i,x[i]!=0][0] == 1]
    idx = lines[line]
    psi = graph.state(edges)
    digits = np.arange(4)
    tr = digits ^ mul[digits,digits]
    for j in b:
        h = np.zeros((4,4), complex)
        for k in (1,2):
            dx, dz = mul[k,x[idx,j]], mul[k,z[idx,j]]
            h[digits ^ dx,digits] += k*(1j**int(tr[mul[dx,dz]]))*(1.-2*tr[mul[dz,digits]])
        eig, vec = np.linalg.eigh(h)
        assert np.min(np.diff(eig)) > 1
        psi = np.moveaxis(np.tensordot(vec.conj().T, psi, axes=(1,j)), 0,j)
    mat = psi.reshape(1024,64)
    rows = np.flatnonzero(np.linalg.norm(mat,axis=1)>1e-10)
    assert len(rows) == 256
    return rows, mat[rows]


def setup(index, target):
    gi = index % 2
    edges = _NEAR_GRAPHS[4][gi]
    bad, = np.flatnonzero(graph.defects(np.array([edges]))[0])
    l,r = P.cuts[bad]
    b = list(r[:2]+l[:3]) if index < 2 else list(rng.choice(r,2,False))+list(rng.choice(l,3,False))
    perm = list(map(int,b)) + sorted(set(range(8))-set(b))
    a = graph.adjacency(np.array([edges]))[0][np.ix_(perm,perm)]
    rows, v = frame(a[graph.a,graph.b], list(range(5)), (index//2)%5)
    u = unit.astype(complex)
    p = np.zeros(256)
    if target is not None:
        y = target.transpose(perm).reshape(1024,64)[rows]
        for _ in range(12):
            left, _, right = np.linalg.svd((np.exp(1j*p[:,None])*v).conj().T @ y)
            u = left @ right
            p = np.angle(np.sum((v@u).conj()*y,axis=1))
    else:
        digits = np.indices((4,)*5).reshape(5,-1)[:,rows]
        for _ in range(14):
            abc = rng.choice(5,3,False)
            p += rng.normal()*np.prod((digits[abc] >> rng.integers(2,size=(3,1))) & 1,axis=0)
        for _ in range(18):
            x,z = map(int,rng.integers(64,size=2))
            sign = np.array([(-1)**((z&i).bit_count()) for i in range(64)])
            t = rng.uniform(-1,1)
            u = np.cos(t)*u + 1j*np.sin(t)*u[:,np.arange(64)^x]*sign*(1j**((x&z).bit_count()))
    return rows, np.exp(1j*p[:,None])*(v@u), perm


protected = [i for i,(l,r) in enumerate(P.cuts) if max(l)<5 or max(r)<5]
assert len(protected)==5
free = sorted(set(range(35))-set(protected))


class Chart:
    def __init__(self, rows, v):
        self.rows, self.v = rows, v
        self.x = np.zeros(256+8192)
        self.cuts = free

    def build(self,x):
        w = x[256:].copy().view(complex).reshape(64,64)
        a = (w-w.conj().T)/2
        h = np.linalg.inv(unit-a)
        d = np.exp(1j*x[:256,None])*self.v
        y = d@(2*h-unit)
        psi = np.zeros((1024,64),complex)
        psi[self.rows] = y

        def pull(g):
            g = g.reshape(1024,64)[self.rows]
            m = (d@h).conj().T@g@h.conj().T
            return np.r_[np.sum(y.conj()*g,axis=1).imag,
                         (m-m.conj().T).copy().view(float).ravel()]
        return psi.reshape(P.shape), pull


class Full:
    def __init__(self,state):
        self.x = state.copy().view(float).ravel()
        self.cuts = list(range(35))

    def build(self,x):
        n = np.linalg.norm(x)
        y = x/n
        def pull(g):
            z = g.copy().view(float).ravel()
            return (z-y*(y@z))/n
        return y.view(complex).reshape(P.shape), pull


class Timeout(Exception):
    pass


def evaluate(model,x,beta,stop,active=None):
    if T() >= next_save:
        checkpoint()
    if T() >= stop:
        raise Timeout
    stats["evaluations"] += 1
    psi,pull = model.build(x)
    values, parts = [], []
    for i in model.cuts if active is None else active:
        cut = P.cuts[i]
        m = P.flatten(psi,cut)
        residual = 256*(m@m.conj().T)-I
        values.append(np.vdot(residual,residual).real/256)
        parts.append((cut,m,residual))
    vals = np.array(values)
    if vals.max() < stats["best"]**2:
        score(psi,stats["current"])
    if active is not None:
        return vals,np.array([pull(P.unflatten(4*(r@m),c)) for c,m,r in parts])
    weights = np.exp(beta*(vals-vals.max()))
    grad = np.zeros_like(psi)
    for w,(cut,m,r) in zip(weights,parts):
        if w>1e-15:
            grad += P.unflatten((4*w)*(r@m),cut)
    return vals.max()+np.log(weights.sum())/beta,pull(grad/weights.sum())


def polish(model,x,stop):
    # Avoid dense 8449-dimensional SQP: relinearize in the span of active gradients.
    for _ in range(1 if dry else 5):
        psi = model.build(x)[0]
        errors = P.cut_errors(psi)
        active = [i for i in model.cuts if errors[i]>errors.max()-.008]
        vals, jac = evaluate(model,x,0,stop,active)
        basis = np.linalg.qr(jac.T,mode="reduced")[0]
        cache = {}
        def constraints(y):
            key = y[:-1].tobytes()
            if key not in cache:
                cache.clear()
                v,j = evaluate(model,x+basis@y[:-1],0,stop,active)
                cache[key] = v,j@basis
            v,j = cache[key]
            return y[-1]-v,np.column_stack((-j,np.ones(len(v))))
        init = np.r_[np.zeros(len(active)),vals.max()]
        res = minimize(lambda y:(y[-1],np.eye(1,len(y),len(y)-1)[0]),init,
                       jac=True,method="SLSQP",constraints=dict(type="ineq",
                       fun=lambda y:constraints(y)[0],jac=lambda y:constraints(y)[1]),
                       options=dict(maxiter=2 if dry else 8, ftol=1e-11))
        old = score(psi,stats["current"])
        for factor in (1,.5,.25,.125):
            trial = x + factor*(basis@res.x[:-1])
            if score(model.build(trial)[0],stats["current"]) < old:
                x = trial
                break
        else:
            break
        model.x = x
        log("slsqp", active=len(active), status=int(res.status))
    return x


def run(model,label,stop):
    stats["current"] = label
    x = model.x
    entry = dict(label=label, initial=score(model.build(x)[0],label))
    stats["endpoints"].append(entry)
    schedule = [(6,80),(32,100),(160,110),(640,95),(2560,85)]
    if isinstance(model,Full):
        schedule = [(8,160),(60,180),(320,160),(1280,120),(5000,80)]
    if dry:
        schedule = [(8,2),(320,2)]
    for k,(beta,iterations) in enumerate(schedule):
        end = T()+(stop-T())/(len(schedule)-k+(0 if isinstance(model,Full) else .8))
        def accept(y):
            model.x = y.copy()
        try:
            result = minimize(lambda y:evaluate(model,y,beta,end),x,jac=True,
                              method="L-BFGS-B",callback=accept,
                              options=dict(maxiter=iterations,ftol=1e-14,gtol=1e-10,maxcor=15))
            model.x = result.x
        except Timeout:
            pass
        x = model.x
        psi = model.build(x)[0]
        entry["endpoint"] = score(psi,label)
        if isinstance(model,Chart):
            entry["protected"] = float(max(P.cut_errors(psi)[protected]))
            assert entry["protected"] < 1e-10
        log("stage", beta=beta, **entry)
        if T() >= stop:
            break
    if isinstance(model,Chart) and T()<stop:
        try:
            polish(model,x,stop)
        except Timeout:
            pass
        psi = model.build(model.x)[0]
        entry["endpoint"] = score(psi,label)
        entry["protected"] = float(max(P.cut_errors(psi)[protected]))
        assert entry["protected"]<1e-10
    log("endpoint",**entry)
    checkpoint()
    return entry["endpoint"],psi


def main():
    log("start", imports=stats["import_s"])
    warm = [np.load(root/"evo"/"best_state.npy",allow_pickle=False).astype(complex)]
    shared = out.parent/"shared_best.npy"
    if shared.exists():
        warm.append(np.load(shared,allow_pickle=False).astype(complex))
    for j,y in enumerate(warm):
        score(y,f"warm{j}")
        log("eligibility", warm=j, minimum_cut=float(P.cut_errors(y).min()))
    checkpoint()
    index = 0
    while T() < deadline-1:
        batch = []
        for arm in range(4):
            if T() >= deadline-1:
                break
            target = None if arm<(1 if dry else 2) else warm[arm%len(warm)]
            rows,v,perm = setup(index,target)
            model = Chart(rows,v)
            label = f"{index}_{'graph' if target is None else 'fit'}"
            log("chart",label=label,perm=perm,rows=len(rows),
                protected=float(max(P.cut_errors(model.build(model.x)[0])[protected])))
            if index==0:
                stats["current"] = label
                d = rng.normal(size=model.x.size)
                d /= np.linalg.norm(d)
                x = d*.3
                eps = 1e-5
                _,g = evaluate(model,x,8,deadline)
                fd = (evaluate(model,x+eps*d,8,deadline)[0]-evaluate(model,x-eps*d,8,deadline)[0])/(2*eps)
                log("gradient",analytic=float(g@d),finite=float(fd))
                assert abs(g@d-fd)<1e-6
            e,y = run(model,label,min(deadline-1,T()+(6 if dry else 245)))
            batch.append((e,label,y.transpose(np.argsort(perm)).copy()))
            index += 1
            if dry and arm==1:
                break
        for e,label,y in sorted(batch)[:2]:
            if T()>=deadline-1:
                break
            if label.endswith("fit"):
                z = warm[0]
                y = np.cos(.12)*y + np.sin(.12)*np.exp(-1j*np.angle(np.vdot(y,z)))*z
            run(Full(y),"release_"+label,min(deadline-1,T()+(6 if dry else 430)))


try:
    main()
except Timeout:
    log("deadline")
finally:
    checkpoint()
