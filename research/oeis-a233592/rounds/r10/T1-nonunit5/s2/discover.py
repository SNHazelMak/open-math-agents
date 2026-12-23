"""Exact conic certificates, offset two and m=v. Run py -X utf8 -B discover.py."""
from math import gcd
from fractions import Fraction
from flint import fmpz_mpoly_ctx, fmpz_mat, fmpz_poly


def matrix(terms, top):
    keys = sorted(set().union(*(t.keys() for t in terms)), key=lambda k: k[::-1])
    keys = [k for k in keys if k[1] <= top]
    rows = [[t.get(k, 0) for t in terms] for k in keys]
    return fmpz_mat(rows)


def scaled(n, c, F, d, div=1):
    z, t = fmpz_mpoly_ctx.get(("z", "t")).gens()
    f = t*F
    r, D = z*z+f, 1+z
    a = 2-z
    P = r*r+c*z*z-2*f
    N = a*P+2*f*(a-f)
    A, L, b, j = n*a, 2+z-r, n*(r+c), n*(2*z-r)
    lam = n*(A*b+n*j*L)
    L = 3*A-n*L
    if F%2==1 and n==2:
        A = A//2
        L = L//2
    G = n*n*(N*(N*D+4*f*f*z)-(a*P)**2*D)//f
    assert G*f == n*n*(N*(N*D+4*f*f*z)-(a*P)**2*D)
    names, terms = [], []
    for g in range(d//2+1):
        for l in range(d-2*g+1):
            mult = G**g * lam**l * D**(d-l-g) * P**(2*(d//2-g))
            for i in range((d-l-2*g)//2+1):
                deg = d-l-2*g-2*i
                for j in range(deg+1):
                    b = deg-j
                    if l and b>1:
                        continue
                    for a in range(min(b,1)+1):
                        y = b-a
                        if l and y:
                            continue
                        names.append((y,a,j,l,g,i))
                        den = F**(2*d-2*l-g-a-j)*div**(d-l)
                        terms.append((den*mult*L**j*A**a*t**i).to_dict())
    assert len(names) == 364
    return names, terms, F**(2*d)*div**d


def primitive(v):
    div = gcd(*v)
    return [int(x)//div for x in v]


def saturated(M):
    K, nn = M.nullspace()
    B = fmpz_mat([primitive(v) for v in K.transpose().tolist()[:nn]])
    H = fmpz_mat(B.transpose().hnf().tolist()[:nn])
    U = H.transpose().inv()*B
    U = fmpz_mat([[int(j) for j in v] for v in U.tolist()])
    assert (M*U.transpose()).is_zero()
    return U


def solve(n,c,F,d,div=1):
    names, terms, den = scaled(n,c,F,d,div)
    top = matrix(terms,d//2)
    U = saturated(top)
    keys = sorted(set().union(*(t.keys() for t in terms)), key=lambda k: k[::-1])
    keys = [k for k in keys if k[1]>d//2]
    B = fmpz_mat([[t.get(k,0) for k in keys] for t in terms])
    C = U*B
    G,T = C.lll(transform=True)
    out = [(i,row) for i,row in enumerate(G.tolist()) if any(row)]
    V = fmpz_mat([T.tolist()[i] for i,row in out])*U
    assert len(out) == 10
    assert (top*V.transpose()).is_zero()
    assert V*B == fmpz_mat([row for i,row in out])
    return names,V,keys,fmpz_mat([row for i,row in out]),den


class Cover:
    H = 10000
    cap = 10000

    def __init__(self,c,F):
        div = 2 if F%2 else 1
        _,V,keys,B,self.den = solve(2,c,F,11,div)
        self.c = c
        rows = B.tolist()
        support = [k for k,row in zip(keys,B.transpose().tolist()) if any(row)]
        self.z,self.t = map(int,map(max,zip(*support)))
        self.polys = []
        for row in rows:
            data = [[0]*(self.z+1) for _ in range(self.t-5)]
            for (i,j),v in zip(keys,row):
                if v:
                    i,j = int(i),int(j)
                    data[j-6][i] = v*self.H**(self.z-i)*self.cap**(2*(self.t-j))
            self.polys.append([fmpz_poly(line) for line in data])
        self.passed = []

    def test(self,m,w):
        center = fmpz_poly([m,w])
        x = Fraction(m-w,self.H)
        P = x**4+self.c*x*x
        threshold = self.den*self.H**self.z*self.cap**(2*(self.t-6)+1)*(1+x)**11*P**10
        # Select a combination on a few Taylor coefficients, then verify all.
        mat = []
        for row in self.polys:
            vals = [v for p in row[:5] for v in (p(center).coeffs()+[0]*13)[:13]]
            mat.append([vals[0]]+[8*v for v in vals[1:]])
        M,T = fmpz_mat(mat).lll(transform=True)
        for idx,v in enumerate(M.tolist()):
            if 8*abs(v[0]) <= sum(map(abs,v[1:])):
                continue
            coeff = T.tolist()[idx]
            const,other = 0,0
            for j,ps in enumerate(zip(*self.polys)):
                y = sum(a*p for a,p in zip(coeff,ps))(center)
                if j==0:
                    const = abs(int(y[0]))
                other += sum(map(abs,map(int,y.coeffs())))
            if other < threshold and 2*const > other:
                self.passed.append((m,w,other*self.cap//threshold))
                return True
        return False

    def run(self):
        a,b = [(12910,13350),(11720,12040),(10760,10940)][self.c]
        while a<b:
            for w in (40,20,10,5,2,1):
                if self.test(a+w,w):
                    a+=2*w
                    break
            else:
                print("FAIL",self.c,a)
                return False
        print("verified",self.c,len(self.passed),max(t[2] for t in self.passed),flush=True)
        return True


if __name__ == "__main__":
    for c in (0,1,2):
        for F in range(1,25):
            if (16+4*c)%F == 0:
                print("testing",c,F,flush=True)
                cover = Cover(c,F)
                assert cover.run()
