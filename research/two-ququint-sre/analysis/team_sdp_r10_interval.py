"""Certify whole spatial blocks by modular Fourier transforms and intervals."""
import argparse
from time import process_time

from analysis.team_sdp_r10_amplitude import BASE, Orbits, cert_block, exact_value, frozen, np, scaled_center
from analysis.team_sdp_r10_spatial import POINTS, REP, Spatial, all_rows, gather
from sympy import nextprime


PREC = 2**80


def primes():
    p = 2**28
    while True:
        p = int(nextprime(p))
        if p % 5 != 1:
            continue
        assert 5*p*p < 2**63
        for g in range(2,p):
            w = pow(g,(p-1)//5,p)
            if w != 1:
                assert pow(w,5,p) == 1
                yield p,w
                break


def ntt(d, a, b, w, p):
    sqrt5 = (1+2*(w+pow(w,4,p))) % p
    assert sqrt5**2 % p == 5
    twiddle = np.array([[pow(w,j*k,p) for j in range(5)] for k in range(5)],dtype=np.int64)
    val = np.stack(((a+sqrt5*b)%p,(a-sqrt5*b)%p),axis=-1).reshape((5,)*d+(2,))
    for k in range(d):
        moved = np.moveaxis(val,k,-2)
        val = np.moveaxis((twiddle @ moved) % p,-2,k)
    return val,sqrt5


class Interval(Spatial):
    def __init__(self, orbit, a, b, den):
        super().__init__(orbit,a,b,den)
        self.ia = a*PREC//den
        self.ib = b*PREC//den
        self.centers0 = {}

    def center0(self, m):
        key = min(tuple(sorted(moved @ np.array([5,1]))) for moved in (m[None]-m[:,None]) % 5)
        if key not in self.centers0:
            self.centers0[key] = scaled_center(*exact_value(self.row0(m),self.a,self.b),self.den)
        return self.centers0[key]

    def entries(self, r, j, mm):
        if r == 0:
            return [self.center0(x) for x in mm]
        free, _, ids, weight = self.stencil(r,j)
        pos = ((mm[:,:5]-mm[:,5:]).transpose(0,2,1).reshape(-1,10) % 5)[:,free]
        coords, take = np.unique(pos,axis=0,return_inverse=True)
        A = self.ia[ids]*weight
        B = self.ib[ids]*weight
        aa,bb = sum(abs(A)),sum(abs(B))
        bound = max(4*aa+5*bb, aa+4*bb)
        M = 1
        numer, rad = np.zeros((2,len(coords)),dtype=object)
        for p,w in primes():
            qa = np.asarray(A%p,dtype=np.int64)
            qb = np.asarray(B%p,dtype=np.int64)
            f,s = ntt(len(free),qa,qb,w,p)
            plus = 4*f[(*coords.T,0)] % p
            minus = 4*f[(*(2*coords%5).T,1)] % p
            n1 = (plus+minus)*pow(2,-1,p) % p
            n2 = (plus-minus)*pow(2*s,-1,p) % p
            mod_inv = pow(M,-1,p)
            numer += M*(((n1.astype(object)-numer)*mod_inv)%p)
            rad += M*(((n2.astype(object)-rad)*mod_inv)%p)
            M *= p
            if M > 2*bound:
                break
        numer = np.where(numer>M//2,numer-M,numer)
        rad = np.where(rad>M//2,rad-M,rad)
        assert max(abs(numer),default=0) <= bound and max(abs(rad),default=0) <= bound
        mult = 5**(10-len(free))
        values = np.array([scaled_center(mult*u,mult*v,PREC) for u,v in zip(numer,rad)],dtype=object)
        # Deterministic comparison against the direct full-field coefficient sum.
        c = scaled_center(*exact_value(self.row(r,j,mm[0]),self.a,self.b),self.den)
        assert abs(values[take[0]]-c) <= 2
        return values[take]


def parity_blocks(basis, matrix):
    index = {row:i for i,row in enumerate(basis)}
    moves = []
    for sx,sy in ((1,1),(-1,1),(1,-1),(-1,-1)):
        labels = (POINTS*np.array([sx,sy]) % 5) @ np.array([5,1])
        moves.append([index[tuple(tuple(sorted(labels[list(part)])) for part in row)] for row in basis])
    moves = np.array(moves)
    ii = np.arange(len(basis))
    rep = moves.min(axis=0) == ii
    for sx,sy in ((1,1),(-1,1),(1,-1),(-1,-1)):
        signs = np.array([1,sx,sy,sx*sy])
        ix = ii[rep & np.all((moves != ii) | (signs[:,None] == 1),axis=0)]
        vals = sum(h*matrix[np.ix_(ix,mv[ix])] for h,mv in zip(signs,moves))
        tri = np.tril_indices(len(ix))
        vals[tri[1],tri[0]] = vals[tri]
        yield (sx,sy),vals


def run(args):
    t = process_time()
    sp = Interval(Orbits(),*frozen())
    charges = REP if args.all else [tuple(args.quad)]
    for idx,quad in enumerate(charges):
        basis = all_rows(args.r,6-args.r,range(25),quad)[quad]
        print(f"degree=({args.r},{6-args.r}) quadratic={quad} full order={len(basis)}",flush=True)
        if args.cap and len(basis)>args.cap:
            rng = np.random.default_rng(103)
            basis = [basis[i] for i in sorted(rng.choice(len(basis),args.cap,replace=False))]
        i,j,groups = gather(sp,basis)
        mat = np.empty((len(basis),len(basis)),dtype=object)
        print(f"shift quotient groups={len(groups)}",flush=True)
        for count,(r,k,take,mm) in enumerate(groups,1):
            val = sp.entries(r,k,mm)
            mat[i[take],j[take]] = mat[j[take],i[take]] = val
            if count % 10 == 0:
                print(f" groups checked={count}/{len(groups)} CPU={process_time()-t:.3f}s",flush=True)
        # Entry rounding contributes <(1+sqrt(5))/(25*2**80)<2**-75.
        blocks = parity_blocks(basis,mat) if args.parity else [((0,0),mat)]
        orders = []
        for signs,block in blocks:
            orders.append(len(block))
            if len(block):
                out = cert_block(block,error=12 if args.parity else 3)
                print(f"parity={signs} order={len(block)} diagnostic_min={out[0]:.12g} {out[1]}"
                      f" CPU={process_time()-t:.3f}s",flush=True)
        assert sum(orders) == len(basis)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--all",action="store_true")
    p.add_argument("--quad",type=int,nargs=3,default=(0,0,0))
    p.add_argument("--r",type=int,choices=(4,5,6),default=6)
    p.add_argument("--cap",type=int,default=0)
    p.add_argument("--parity",action="store_true")
    args = p.parse_args()
    assert not (args.cap and args.parity), "a sampled basis need not be closed under signs"
    run(args)
