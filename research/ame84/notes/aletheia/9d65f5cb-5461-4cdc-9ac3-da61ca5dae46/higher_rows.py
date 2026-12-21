"""Sparse evaluation of selected six-/seven-site rows of the saved 5-site lift."""
from fractions import Fraction as Q
from itertools import product
from raw_five import HERE, cv, gzip, json, np, pack, rc, rot, word

G=0x44444444


def small_solutions(target,k,side=None):
    # Solve u + R^k u = target for an unconstrained physical label.
    jump=lambda j: 4*(j//4)+(j+k)%4
    digits=word(target)
    orbits=[]
    seen=set()
    for i in range(8):
        if i in seen:
            continue
        orb=[i]
        while jump(orb[-1])!=i:
            orb.append(jump(orb[-1]))
        seen.update(orb)
        orbits.append(orb)
        if np.bitwise_xor.reduce([digits[j] for j in orb]):
            return
    choices=[]
    for orb in orbits:
        allowed=set(range(16))
        offset=0
        for i,j in enumerate(orb):
            if i:
                offset^=digits[j]
            if side is not None and j not in side:
                allowed.intersection_update({offset})
        choices.append(sorted(allowed))
    for starts in product(*choices):
        u=[0]*8
        for orb,t in zip(orbits,starts):
            u[orb[0]]=t
            for j in orb[1:]:
                t^=digits[j]
                u[j]=t
        yield pack(u)


def turn(u,k):
    for _ in range(k):
        u=rot(u)
    return u


def step(u,k):
    sg=1
    for _ in range(k):
        u=rot(u)
        if (u^(u>>16))&1:
            sg=-sg
    return sg


def phase(u,v):
    return rc.pauli_phase(word(u),word(v))


def eligible(u,A):
    v=word(u)
    return all((d not in (0,4)) if i in A else d==0 for i,d in enumerate(v))


def inH(u):
    a=word(u)
    p=[a[i]^a[j] for i,j in cv.PAIRS]
    return p[0] in (0,4) and len(set(p))==1


def calc(w,A,a,means,scale_map):
    ww=rc.word(w)
    w=pack(ww)
    mask=pack(tuple(0 if i in A else 15 for i in range(8)))
    assert not mask&w
    mw=means[ww]
    # Ordered H-H mean products include both anchors of this raw cut row.
    baseline=sum((-1)**(phase(u,u^w)//2)*m*means.get(word(u^w),0)
                 for b,m in means.items() if not (u:=pack(b))&mask and m and
                 not phase(u,u^w)%2)
    related={}
    for k,h in product((1,2,3),(0,G)):
        for u in small_solutions(w^h,k):
            if u&mask or not a(u):
                continue
            v=u^w
            assert v==turn(u,k)^h
            sg=step(u,k)
            if h:
                e=phase(v^h,h)
                assert not e%2
                sg*=(-1)**(e//2)
            assert related.setdefault(u,sg)==sg
    for u,sg in related.items():
        v=u^w
        e=phase(u,v)
        if e%2:
            continue
        baseline+=(-1)**(e//2)*(sg*a(u)-means.get(word(u),0)*means.get(word(v),0))
    # Each fresh leg's g translate has weight 8; it is absent on A.
    # For equal rotations the output has weight <=5, unlike these probes.
    repair=Q(0)
    touched=0
    for side,scales in scale_map.items():
        side=set(map(int,side))
        for b,h in scales.items():
            b,h=int(b),Q(h)
            for j,k in product(range(4),range(1,4)):
                # u+R^k(u+b)=R^(-j)w. No free labels outside side.
                tar=turn(w,-j%4)^turn(b,k)
                # Reject impossible complement coordinates before any large enumeration.
                if any(d and i not in side and (4*(i//4)+(i-k)%4) not in side
                       for i,d in enumerate(word(tar))):
                    continue
                for u in small_solutions(tar,k,side):
                    if not eligible(u,side) or not eligible(u^b,side) or inH(u) or inH(u^b):
                        continue
                    v=u^b
                    e=phase(u,v)
                    if e%2:
                        continue
                    U,V=turn(u,j),turn(v,(j+k)%4)
                    assert U^V==w
                    E=phase(U,V)
                    if U&mask or V&mask or E%2:
                        continue
                    q=min(a(u),a(v))
                    if q:
                        repair+=(-1)**((E+e)//2)*step(u,j)*step(v,(j+k)%4)*h*q
                        touched+=1
    rhs=4**(2*len(A)-8)*mw
    print("cut",A,"output",ww,"rhs",rhs,"baseline",baseline,
          "ordered corrections",touched,"correction",repair,"residual",baseline+repair-rhs,flush=True)
    return baseline+repair-rhs


def main():
    from check_extension import physical_readouts
    data=json.loads(gzip.decompress((cv.HERE/"extended_primal.json.gz").read_bytes()))
    table,den,key,_=cv.decode_primal(data["primal"])
    from functools import lru_cache
    @lru_cache(maxsize=131072)
    def a(u):
        return Q(table[key(word(u))],den)
    p=np.asarray(list(map(int,data["p_num"])),np.int64)
    md=4*int(data["p_den"])
    basis=cv.sector()
    means={}
    for f in ("L","G"):
        vals=physical_readouts(f,p,*basis)
        means.update({cv.physical(f,x):Q(int(v),md) for x,v in zip(product(range(16),repeat=4),vals) if v})
    scales=json.loads((HERE/"five_scales.json").read_text())
    for w,lo,hi in ((582,-19,-18),(74272,12,13)):
        A=tuple(i for i,d in enumerate(rc.word(w)) if d)
        assert lo<calc(w,A,a,means,scales)<hi
    print("The particular stored five-site lift is not a six-/seven-site completion.")


if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run without -O")
    main()
