"""Sparse two-replica real moment Gram, with exact integer dual replay."""
from pathlib import Path
from itertools import permutations
from contextlib import redirect_stdout, redirect_stderr
import argparse
import json
import os
import time

import numpy as np
import scipy.sparse as sp
import cvxpy as cp

HERE = Path(__file__).resolve().parent


def save(name, value):
    p = HERE / (name + ".part")
    p.write_text(json.dumps(value), encoding="utf-8")
    os.replace(p, HERE / name)


def log(**fields):
    with (HERE / "progress.jsonl").open("a", encoding="utf-8") as f:
        f.write(json.dumps(dict(time=time.time(), **fields)) + "\n")


# A signed permutation takes wire i to p[i] and applies D on INPUT mask m.
P = list(permutations(range(4)))
def idx(p, m=0):
    return 16*P.index(tuple(p))+m


def tables():
    def moved(mask, p):
        return sum(((mask >> p[i]) & 1) << i for i in range(4))
    M = np.empty((384, 384), dtype=np.int16)
    tr, fp = [], []
    for i, p in enumerate(P):
        for j, q in enumerate(P):
            base = idx([p[k] for k in q])
            masks = np.array([moved(m, q) for m in range(16)])
            M[16*i:16*i+16,16*j:16*j+16] = base + (masks[:,None] ^ np.arange(16))
        for m in range(16):
            left = set(range(4))
            count, zero = 0, False
            while left:
                v = next(iter(left))
                cycle = 0
                while v in left:
                    left.remove(v)
                    cycle |= 1 << v
                    v = p[v]
                count += 1
                zero |= bool((m & cycle).bit_count() % 2)
            tr.append(-1 if zero else 4-count)
            fp.append(m | sum(1 << j for j in range(4) if j != p[j]))
    return M, (M==0).argmax(axis=1), np.array(tr), np.array(fp)


M, INV, TR, FP = tables()


def contractions():
    # Close one replica's wires against identity. Remaining paths still
    # permute the two open wires, with the path parity as their D mask.
    flags = np.zeros((2,384),dtype=int)
    killed = np.zeros((2,384),dtype=bool)
    for r in range(2):
        closed = {2*r,2*r+1}
        for g in range(384):
            p,mask = P[g//16],g%16
            seen = set()
            for a in set(range(4))-closed:
                v = a
                parity = 0
                while True:
                    parity ^= (mask>>v)&1
                    seen.add(v)
                    v = p[v]
                    if v not in closed:
                        break
                if a!=v or parity:
                    flags[r,g] |= 1<<a
            for a in closed-seen:
                if a in seen:
                    continue
                v,parity = a,0
                while v not in seen:
                    seen.add(v)
                    parity ^= (mask>>v)&1
                    v = p[v]
                killed[r,g] |= bool(parity)
    return flags,killed


EFF,KILLED = contractions()
# Wires (a,b,a',b'). Pairs are (0,2),(1,3) inside each physical cycle.
# T² swaps each pair, with a D on destination a (input b).
L = idx((1,0,2,3),2)
R = idx((0,1,3,2),8)
W = idx((2,3,0,1))
SA, SB = idx((2,1,0,3)), idx((0,3,2,1))


class Model:
    def __init__(self, mode):
        self.mode = mode
        self.k = 2 if mode == "four" else 4
        self.d = 2 if mode == "four" else 4
        # One free moment label per signed H-double-coset, further identified
        # under inverse. Pair relabeling averages the functional, not a ray.
        gens = [(W,1)] + ([] if mode=="four" else [(L,-1),(R,-1)])
        group = {0:1}
        todo = [0]
        while todo:
            a = todo.pop()
            for b,s in gens:
                x = int(M[a,b])
                if x not in group:
                    group[x] = group[a]*s
                    todo.append(x)
                assert group[x] == group[a]*s
        self.T = np.array([M[M[a],b] for a in group for b in group])
        self.group = list(group)
        self.s = np.array([group[a]*group[b] for a in group for b in group])
        if mode != "four":
            # Independent physical within-pair rotations L R, powers 0..3.
            z = M[L,R]
            red = np.arange(384)
            y = 0
            for _ in range(4):
                red = np.minimum(red,M[M[y],INV[y]])
                y = M[y,z]
            self.red = red
        else:
            self.red = np.arange(384)
        self.mask = np.array([i.bit_count() for i in range(16)])
        self.cache = {}

    def ordered(self, w):
        if self.mode == "cycle":
            return tuple(sorted(w[:2])+sorted(w[2:]))
        return tuple(sorted(w))

    def lookup(self, word):
        w = self.ordered(self.red[list(word)])
        if w in self.cache:
            return self.cache[w]
        q = self.T[:,w]
        f = FP[q]
        def flat(a):
            if self.mode=="cycle":
                return (a[:,:2]==0).all(axis=1) | (a[:,2:]==0).all(axis=1)
            return self.mask[a].sum(1)<=self.k
        valid = np.zeros(len(f),bool)
        for r,bits in enumerate((3,12)):
            valid |= flat(f&bits) & (flat(EFF[r,q]) | KILLED[r,q].any(axis=1))
        # The within-pair rotations preserve each footprint size, trace and
        # (in cycle control) half membership, so conjugacy compression is safe.
        if np.any(valid):
            ex = TR[q[valid]]
            expo = np.where((ex<0).any(axis=1),0,ex.sum(axis=1))
            # A closed path can traverse several wires of the first copy:
            # use the full space dimension as a universal trace denominator.
            num = np.where((ex<0).any(axis=1),0,self.d**(4*self.k-expo))
            vals = set(map(int,np.unique(self.s[valid]*num)))
            if len(vals)!=1:
                # Direct equality inconsistency. Preserve both signed values.
                raise Direct(w, sorted(vals))
            ans = (None, vals.pop())
        else:
            def encode(arr):
                arr = self.red[arr]
                if self.mode=="cycle":
                    arr = np.column_stack((np.sort(arr[:,:2],1),np.sort(arr[:,2:],1)))
                else:
                    arr = np.sort(arr,1)
                return arr @ (512**np.arange(self.k,dtype=np.int64))
            labels = np.minimum(encode(q),encode(INV[q]))
            key = labels.min()
            signs = self.s[labels==key]
            ans = ((int(key),int(signs[0])) if np.all(signs==signs[0]) else (None,0))
        if len(self.cache) >= 30000:
            self.cache.clear()
        self.cache[w] = ans
        return ans

    def gram(self, words):
        n = len(words)
        known = np.zeros((n,n),dtype=np.int64)
        unknown = {}
        for i,u in enumerate(words):
            prod = M[INV[u],words[i:]]
            for j,row in enumerate(prod,i):
                key,v = self.lookup(row)
                if key is None:
                    known[i,j] = known[j,i] = v
                else:
                    unknown.setdefault(key,[]).append((i,j,v))
        assert np.all(known.diagonal()==self.d**(4*self.k))
        return known,unknown


class Direct(Exception):
    pass


def exact(model, words, Z):
    A,U = model.gram(np.array(words))
    n = len(A)
    if len(Z)!=n or any(len(row)!=n for row in Z):
        return False
    if any(type(x) is not int for row in Z for x in row):
        return False
    if any(Z[i][j]!=Z[j][i] for i in range(n) for j in range(i)):
        return False
    if any(sum(Z[i][j]*s for i,j,s in entries)!=0 for entries in U.values()):
        return False
    if sum(int(A[i,j])*Z[i][j] for i in range(n) for j in range(n))>=0:
        return False
    return positive(Z)


def positive(Z):
    # Fraction-free symmetric elimination (strict LDL pivots suffice).
    n = len(Z)
    B = [r[:] for r in Z]
    prev = 1
    for i in range(n):
        p = B[i][i]
        if p<=0:
            return False
        for j in range(i+1,n):
            for k in range(j,n):
                z,r = divmod(p*B[j][k]-B[i][j]*B[i][k],prev)
                assert r==0
                B[j][k]=z
        prev=p
    return True


def primal(A,U,denom,coords,scale):
    if type(scale) is not int or scale<=0 or set(coords)!=set(map(str,U)) or any(type(v) is not int for v in coords.values()):
        return False
    B = [[int(v)*scale for v in row] for row in A]
    for key,entries in U.items():
        v = coords[str(key)]*denom
        for i,j,s in entries:
            B[i][j] = B[j][i] = s*v
    return positive(B)


def local_check():
    # Independent tensor enumeration with D=diag(1,-1); support and loop
    # parity are dimension-independent for the even dimensions here.
    for g in range(384):
        x=np.zeros((16,16),dtype=int)
        p=P[g//16]
        for i in range(16):
            j=sum(((i>>a)&1)<<p[a] for a in range(4))
            x[j,i]=(-1)**((i & (g%16)).bit_count())
        assert x.trace()==(0 if TR[g]<0 else 2**(4-int(TR[g])))
        for r in range(2):
            kernel=np.trace(x.reshape(4,4,4,4),axis1=1-r,axis2=3-r)
            assert bool(KILLED[r,g])==bool(not kernel.any())
            if not kernel.any():
                continue
            for b in range(2):
                xb=np.eye(4,dtype=int)[np.arange(4)^(1<<b)]
                zb=np.diag([(-1)**((i>>b)&1) for i in range(4)])
                nontrivial=not (np.array_equal(kernel@xb,xb@kernel) and np.array_equal(kernel@zb,zb@kernel))
                assert nontrivial==bool(EFF[r,g] & (1<<(2*(1-r)+b)))
    log(exact="all 768 half contractions checked by binary tensor enumeration")


def trial(model, words, tag):
    words = np.array(words, dtype=int)
    A,U = model.gram(words)
    n = len(A)
    denom = model.d**(4*model.k)
    expr = cp.Constant(A/denom)
    if U:
        row,col,sig = [],[],[]
        for a,items in enumerate(U.values()):
            for i,j,s in items:
                assert i!=j
                row.extend([i*n+j,j*n+i]); col.extend([a,a]); sig.extend([s,s])
        B = sp.csc_matrix((sig,(row,col)),shape=(n*n,len(U)))
        x = cp.Variable(len(U))
        expr = expr + cp.reshape(B @ x,(n,n),order="C")
    t = cp.Variable()
    psd = expr-t*np.eye(n) >> 0
    prob = cp.Problem(cp.Maximize(t),[psd])
    prob.solve(solver="SCS",eps=2e-6,max_iters=6000,verbose=False)
    val = float(t.value) if t.value is not None else None
    log(mode=model.mode,tag=tag,n=n,unknown=len(U),margin=val,status=prob.status)
    if val is not None and val < -1e-5 and psd.dual_value is not None:
        Z = np.rint(psd.dual_value*10**9).astype(np.int64)
        Z = np.triu(Z)+np.triu(Z,1).T
        for entries in U.values():
            residual = sum(int(Z[i,j])*s for i,j,s in entries)
            i,j,s = entries[0]
            Z[i,j] -= s*residual
            Z[j,i] = Z[i,j]
        Z[np.diag_indices(n)] += max(2, 2-int(np.floor(np.linalg.eigvalsh(Z.astype(float))[0])))
        zz = Z.tolist()
        if exact(model,words,zz):
            save("cert_"+model.mode+".json",dict(mode=model.mode,words=words.tolist(),dual=zz))
            return "certificate"
    if val is not None and val>1e-4 and (model.mode=="cycle" or not (HERE/"contracted_target_primal.json").exists()):
        scale=2**20
        coords = dict(zip(map(str,U),map(int,np.rint(x.value*scale)))) if U else {}
        if primal(A,U,denom,coords,scale):
            name="cycle_primal.json" if model.mode=="cycle" else "contracted_target_primal.json"
            save(name,dict(mode=model.mode,words=words.tolist(),scale=scale,coords=coords))
            log(mode=model.mode,tag=tag,exact="strictly feasible sampled Gram",file=name)
    return "feasible" if val is not None and val>=-2e-5 else "inconclusive"


def sample(model,seed,n):
    rng = np.random.default_rng(seed)
    k = model.k
    # Local single-site replica swaps give the complete shadow in the control.
    swap = [0,SA,SB,W]
    if model.mode=="four":
        return [[swap[i%4],swap[i//4]] for i in range(16)]
    base = [[swap[(m>>(2*j))&3] for j in range(k)] for m in range(128)]
    if model.mode=="cycle":
        # Independent rows supported on cycle half A (positive definite).
        return [[swap[m%4],swap[m//4],0,0] for m in range(16)]
    rng.shuffle(base)
    if seed%4==3:
        # Complete translates of several coupled cut-swap vectors. Eliminate
        # exact +/- duplicate columns coming from their right H action.
        used, packet = set(), []
        for root in base:
            for h in model.group:
                w = M[h,root]
                key = min(tuple(M[w,g]) for g in model.group)
                if key not in used:
                    used.add(key)
                    packet.append(list(w))
            if len(packet)>=n-1:
                break
        base = packet[:n-1]
    elif seed%3==1:
        # A tensor-product window on two pairs, closed under many quotients.
        local = [0,SA,SB,W,L,R,M[L,R],M[SA,L],M[R,SB]]
        rng.shuffle(local)
        side = min(len(local),int(np.sqrt(n)))
        base = [[a,b,0,0] for a in local[:side] for b in local[:side]]
    elif seed%3==2:
        # Coupled full-support rows: left-translate one common shadow window
        # by a global T² on only one replica (whose character is -1).
        take=max(3,n//4)
        base=base[:take]
        base += [[int(M[L,x]) for x in w] for w in base]
    else:
        base = base[:max(5,n//4)]
    base = [[0]*k]+base
    out = list(dict.fromkeys(map(tuple,base)))
    gate = [L,R,M[L,R],idx((1,0,2,3)),idx((0,1,3,2)),1,2,4,8,SA,SB]
    while len(out)<n:
        w = list(out[int(rng.integers(len(out)))])
        j = int(rng.integers(k))
        w[j] = int(M[rng.choice(gate),w[j]])
        if tuple(w) not in out:
            out.append(tuple(w))
    return out


def joint_exact(model,windows,duals):
    if len(windows)!=len(duals) or not windows:
        return False
    terms={}
    const=0
    for words,Z in zip(windows,duals):
        A,U=model.gram(np.array(words))
        n=len(A)
        if len(Z)!=n or any(len(row)!=n for row in Z):
            return False
        if any(type(x) is not int for row in Z for x in row) or any(Z[i][j]!=Z[j][i] for i in range(n) for j in range(i)):
            return False
        if not positive(Z):
            return False
        const+=sum(int(A[i,j])*Z[i][j] for i in range(n) for j in range(n))
        for key,entries in U.items():
            terms[key]=terms.get(key,0)+sum(Z[i][j]*s for i,j,s in entries)
    return const<0 and not any(terms.values())


def joint_trial(model,windows,tag):
    mats=[model.gram(np.array(w)) for w in windows]
    ids={key:i for i,key in enumerate(sorted(set().union(*(set(U) for _,U in mats))))}
    x=cp.Variable(len(ids)) if ids else None
    t=cp.Variable()
    cs=[]
    for A,U in mats:
        n=len(A)
        expr=cp.Constant(A/model.d**(4*model.k))
        row,col,sig=[],[],[]
        for key,entries in U.items():
            for i,j,s in entries:
                row.extend([i*n+j,j*n+i]); col.extend([ids[key]]*2); sig.extend([s]*2)
        if row:
            B=sp.csc_matrix((sig,(row,col)),shape=(n*n,len(ids)))
            expr=expr+cp.reshape(B@x,(n,n),order="C")
        cs.append(expr-t*np.eye(n)>>0)
    problem=cp.Problem(cp.Maximize(t),cs)
    problem.solve(solver="SCS",eps=3e-6,max_iters=6000,verbose=False)
    val=float(t.value) if t.value is not None else None
    log(mode="target",tag=tag,joint=list(map(len,windows)),unknown=len(ids),margin=val,status=problem.status)
    if val is None or val>=-1e-5:
        return False
    duals=[]
    first,tot={},{}
    for b,((A,U),c) in enumerate(zip(mats,cs)):
        if c.dual_value is None:
            return False
        Z=np.triu(np.rint(c.dual_value*10**10).astype(np.int64))
        Z+=np.triu(Z,1).T
        duals.append(Z)
        for key,entries in U.items():
            first.setdefault(key,(b,*entries[0]))
            tot[key]=tot.get(key,0)+sum(int(Z[i,j])*s for i,j,s in entries)
    for key,(b,i,j,s) in first.items():
        duals[b][i,j]-=tot[key]*s
        duals[b][j,i]=duals[b][i,j]
    for Z in duals:
        Z[np.diag_indices(len(Z))]+=max(2,2-int(np.floor(np.linalg.eigvalsh(Z.astype(float))[0])))
    zz=[z.tolist() for z in duals]
    windows=[np.array(w).tolist() for w in windows]
    if joint_exact(model,windows,zz):
        save("cert_target.json",dict(mode="target",windows=windows,duals=zz))
        return True
    return False


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check")
    ap.add_argument("--controls",action="store_true")
    ap.add_argument("--local-check",action="store_true")
    args = ap.parse_args()
    if args.local_check:
        local_check()
        return
    if args.check:
        c=json.loads((HERE/args.check).read_text())
        model=Model(c["mode"])
        if "direct" in c:
            try:
                model.lookup(c["direct"])
            except Direct as err:
                assert list(err.args[1])==c["values"]
                return
            raise ValueError("conflict not reproduced")
        if "windows" in c:
            assert joint_exact(model,c["windows"],c["duals"])
            return
        words=np.array(c["words"])
        assert words.ndim==2 and words.shape[1]==model.k and np.all((0<=words)&(words<384))
        if "dual" in c:
            assert exact(model,words,c["dual"])
        else:
            A,U=model.gram(words)
            assert primal(A,U,model.d**(4*model.k),c["coords"],c["scale"])
        return
    for mode,expected in [("cycle","feasible"),("four","certificate")]:
        model=Model(mode)
        result=trial(model,sample(model,0,16),"control")
        assert result==expected,(mode,result)
    if args.controls:
        return
    model=Model("target")
    checkpoint = HERE/"checkpoint.json"
    first = json.loads(checkpoint.read_text())["next_seed"] if checkpoint.exists() else 0
    for seed in range(first,10000):
        sizes=(24,40,64,80,96)
        n = sizes[seed%5]
        try:
            if trial(model,sample(model,seed,n),seed)=="certificate":
                return
            if seed%5==4:
                windows=[sample(model,s,sizes[s%5]) for s in range(seed-4,seed+1)]
                if joint_trial(model,windows,seed):
                    return
        except Direct as err:
            w,vs=err.args
            save("cert_target.json",dict(mode="target",direct=list(map(int,w)),values=vs))
            return
        save("checkpoint.json",dict(completed_seed=seed,next_seed=seed+1))


if __name__=="__main__":
    import traceback
    with (HERE/"diagnostics.log").open("a",encoding="utf-8",buffering=1) as stream:
        with redirect_stdout(stream),redirect_stderr(stream):
            try:
                main()
            except Exception:
                traceback.print_exc()
                raise SystemExit(1)
