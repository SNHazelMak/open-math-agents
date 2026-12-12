"""Check (4,2) parity blocks on the exact Fourier-pin kernel quotient."""
import argparse
from collections import Counter
from time import process_time

from analysis.team_sdp_r10_amplitude import Orbits, cert_block, frozen, np
from analysis.team_sdp_r10_interval import Interval
from analysis.team_sdp_r10_spatial import POINTS, REP, all_rows, gather


PRIME = 101
POSITION = np.array([5,1])


def sectors(basis, index):
    actions = []
    for sx,sy in ((1,1),(-1,1),(1,-1),(-1,-1)):
        labels = (POINTS*np.array([sx,sy]) % 5) @ POSITION
        actions.append([index[tuple(tuple(sorted(labels[list(part)])) for part in row)] for row in basis])
    moves = np.array(actions)
    ii = np.arange(len(basis))
    rep = moves.min(axis=0) == ii
    out = []
    for sx,sy in ((1,1),(-1,1),(1,-1),(-1,-1)):
        sig = np.array([1,sx,sy,sx*sy])
        cols = ii[rep & np.all((moves != ii) | (sig[:,None] == 1),axis=0)]
        out.append(((sx,sy),sig,cols))
    assert sum(len(cols) for _,_,cols in out) == len(basis)
    return moves,out


def pin_generators(quad, index):
    def record(out, a, b, c):
        key = (tuple(sorted(a)),tuple(sorted(b)))
        out[index[key]] += c

    for a, i in enumerate(POINTS):
        b = int((-i % 5) @ POSITION)
        if b < a:
            continue
        for u in POINTS:
            for w in POINTS:
                q = (2*np.outer(i,i)-np.outer(u,w)-np.outer(w,u)) % 5
                if (q[0,0],q[0,1],q[1,1]) != quad:
                    continue
                row = Counter()
                for x in POINTS:
                    t, y, z, h = (((x+k) % 5) @ POSITION for k in (0,u-w,u,-w))
                    record(row,(a,b,t,y),(z,h),26)
                d = int(not u.any())+int(not w.any())
                if d:
                    for j in range(25):
                        for k in range(25):
                            record(row,(a,b,j,k),(j,k),-d)
                z = np.zeros(len(index),dtype=np.int64)
                ids, weights = zip(*row.items())
                z[list(ids)] = weights
                yield z


def complement(ker, moves, sig, cols):
    stab = (moves[:,cols] == cols).sum(axis=0)
    inverses = np.array([pow(int(x),-1,PRIME) for x in stab])
    proj = np.einsum("r,irc->ic",sig,ker[:,moves[:,cols]])*inverses % PRIME
    pivots = {}
    for row in proj:
        for pivot,v in pivots.items():
            row = (row-row[pivot]*v) % PRIME
        support = np.flatnonzero(row)
        if len(support):
            p = support[0]
            pivots[p] = row*pow(int(row[p]),-1,PRIME) % PRIME
    return cols[sorted(set(range(len(cols)))-pivots.keys())]


def run(args):
    t = process_time()
    sp = Interval(Orbits(),*frozen())
    for quad in (REP if args.all else [tuple(args.quad)]):
        basis = all_rows(4,2,range(25),quad)[quad]
        print(f"degree=(4,2) quadratic={quad} full order={len(basis)}",flush=True)
        index = {row:i for i,row in enumerate(basis)}
        moves,parts = sectors(basis,index)
        ker = np.array(list(pin_generators(quad,index)),dtype=np.int64)
        compiled = []
        requests = []
        for chi,sig,cols in parts:
            kept = complement(ker,moves,sig,cols)
            print(f"parity={chi} order={len(cols)} independent kernel={len(cols)-len(kept)}",
                  flush=True)
            i,j = np.tril_indices(len(kept))
            ii = np.broadcast_to(kept[i],(4,len(i)))
            jj = moves[:,kept[j]]
            packed = np.minimum(ii,jj)*len(basis)+np.maximum(ii,jj)
            requests.append(packed.ravel())
            compiled.append((chi,sig,kept,i,j,packed))
        wanted = np.unique(np.concatenate(requests))
        i,j = divmod(wanted,len(basis))
        _,_,groups = gather(sp,basis,i,j)
        val = np.empty(len(i),dtype=object)
        print(f"quotient entries requested={len(i)} shift groups={len(groups)}",flush=True)
        for count,(r,k,take,mm) in enumerate(groups,1):
            val[take] = sp.entries(r,k,mm)
            if count % 10 == 0:
                print(f" groups checked={count}/{len(groups)} CPU={process_time()-t:.3f}s",flush=True)
        for chi,sig,kept,i,j,packed in compiled:
            n = len(kept)
            local = np.empty((n,n),dtype=object)
            sc = sig.astype(object) @ val[np.searchsorted(wanted,packed)]
            local[i,j] = local[j,i] = sc
            out = cert_block(local,error=12)
            print(f"parity={chi} quotient={n} diagnostic_min={out[0]:.12g} {out[1]}"
                  f" CPU={process_time()-t:.3f}s",flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--all",action="store_true")
    p.add_argument("--quad",type=int,nargs=3,default=(0,0,0))
    run(p.parse_args())
