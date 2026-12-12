"""Exact coloured marginal spectra and party incidence/symmetry tests."""
from model import *

def spectral_type(c):
    ps=[]
    for a,b in normalizer(c):
        if a==b==0:continue
        m=logical(a,b)
        p=np.array([np.vdot(V0,m@V0),2*np.vdot(V0,m@V1).real,np.vdot(V1,m@V1)])
        if not np.any(p):continue
        assert np.all(p.imag==0)
        k=0 if p.real.sum()>0 else 2
        ps.append((a,b,((a&b).bit_count()+k)%4,tuple(map(int,(-1)**(k//2)*p.real))))
    if not ps:return '0'
    if len(ps)==1:
        assert ps[0][-1]==(0,8,8)
        return 'A'
    assert len(ps)==3 and all(p[-1]==(4,0,0) for p in ps)
    a,b,k,_=ps[0];c,d,t,_=ps[1];x,z,r,_=ps[2]
    assert (a^c,b^d,(k+t+2*(b&c).bit_count())%4)==(x,z,r)
    return 'B'

def main():
    tag={frozenset(c):spectral_type(c) for n in range(1,5) for c in combinations(range(8),n)}
    for n in range(1,5):print("subset size",n,Counter(t for c,t in tag.items() if len(c)==n))
    lines={c for c,t in tag.items() if len(c)==3 and t!='0'}
    aut=[]; coloured=[];coordinates=None
    points=list((x,y) for x in range(3) for y in range(3) if x or y)
    affine={frozenset(c) for c in combinations(range(8),3) if all(sum(points[i][j] for i in c)%3==0 for j in (0,1))}
    for p in permutations(range(8)):
        def image(c):return frozenset(p[i] for i in c)
        dest={image(c) for c in lines}
        if dest==affine and coordinates is None:coordinates=[points[p[i]] for i in range(8)]
        if dest!=lines:continue
        aut.append(p)
        if all(tag[image(c)]==t for c,t in tag.items()):coloured.append(p)
    print("map to nonzero F3^2 points",coordinates,"aut",len(aut),"spectral-colour aut",len(coloured))
    assert coordinates and len(aut)==48
    v0,v1=coeffs(V0),coeffs(V1)
    # Exact coordinate ray test, using both independent basis vectors as polynomials
    # at degree-one u. Test possible phase by cross-multiplication of degree <=2 expressions.
    def equal_ray(a,b,c,d):
        i=REPS[0]
        return (np.array_equal(a*c[i],c*a[i]) and np.array_equal(b*d[i],d*b[i])
                and np.array_equal(a*d[i]+b*c[i],c*b[i]+d*a[i]))
    found=[]
    for p in coloured:
        a=v0.reshape(SHAPE).transpose(np.argsort(p)).ravel()
        b=v1.reshape(SHAPE).transpose(np.argsort(p)).ravel()
        if equal_ray(a,b,v0,v1):found.append(p)
    print("plain permutation ray stabilizers (canonical frame)",found)

if __name__=="__main__":
    main()
