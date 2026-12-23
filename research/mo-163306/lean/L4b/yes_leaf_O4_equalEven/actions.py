"""Solve the power and triple-overlap equations for EE1 extensions of C4 x C2^4."""
from itertools import combinations, product

def span(rows):
    piv = {}
    for x in rows:
        while x:
            h = x.bit_length()-1
            if h not in piv:
                piv[h] = x
                break
            x ^= piv[h]
    return piv

def nullspace(rows, n):
    piv = span(rows)
    cols = sorted(piv.items())
    out = []
    for i in range(n):
        if i in piv:
            continue
        x = 1 << i
        for j,row in cols:
            if (row & x).bit_count() % 2:
                x |= 1 << j
        out.append(x)
    return out

def apply(A,x):
    r = 0
    while x:
        r ^= A[(x & -x).bit_length()-1]
        x &= x-1
    return r

def eq(A,i):
    out = [0]*8
    for j,x in enumerate(A):
        for k in range(8):
            if x >> k & 1:
                out[k] ^= 1 << (8*i+j)
    return out

def add(*rows):
    z = 0
    for x in rows:
        z ^= x
    return z

def cross(i,j):
    a,b = sorted((i,j))
    return 5+b*(b-1)//2+a

def exts(A,doubles=(0,0,0)):
    rows = []
    T = A[0]
    norm = [[apply(T,apply(T,x)) for x in T]]+A[1:]
    if any(doubles):
        sq = [0]*5+list(doubles)
        assert all(not apply(sq,x) for delta in A for x in delta)
        norm=[norm[0]]+[[x^y for x,y in zip(sq,row)] for row in A[1:]]
    for i in range(5):
        rows.extend(eq(A[i],i))
    for i,j in combinations(range(5),2):
        for a,b in ((i,j),(j,i)):
            rows.extend(map(add,eq(A[b],a),eq(norm[a],cross(a,b))))
    for i,j,k in combinations(range(5),3):
        rows.extend(map(add,eq(A[k],cross(i,j)),eq(A[i],cross(j,k)),eq(A[j],cross(k,i))))
    return nullspace(rows,120)

def parts(x):
    return [(x>>(8*i)) & 255 for i in range(15)]

def twisted(A):
    """Also allow [v,t]=l mod X. Compare the two reductions of each critical word."""
    zero=[0]*8
    delta=[eq(a,0) for a in A]
    m=[4,2,2,2,2]
    def reduce(word,first):
        tails=zero[:]
        while True:
            if first is None:
                first=next((i for i,a in enumerate(word)
                    if (i+1<len(word) and word[i+1]<a) or word[i:i+m[a]]==[a]*m[a]),None)
                if first is None:
                    return word,tails
            i=first
            a=word[i]
            if i+1<len(word) and word[i+1]<a:
                b=word[i+1]
                k=cross(a,b)
                rhs=[b,a]+([4] if (a,b)==(1,0) else [])
                skip=2
            else:
                k=a
                rhs=[]
                skip=m[a]
            rest=word[i+skip:]
            v=[1<<(k*8+j) for j in range(8)]
            for g in rest:
                v=[x ^ add(*(v[j] for j in range(8) if y>>j&1)) for x,y in zip(v,delta[g])]
            tails=[x^y for x,y in zip(tails,v)]
            word=word[:i]+rhs+rest
            first=None
    rows=[]
    def compare(word,j):
        left,u=reduce(word,0)
        right,v=reduce(word,j)
        assert left==right
        rows.extend(map(add,u,v))
    for i in range(5):
        compare([i]*(m[i]+1),1)
    for i,j in combinations(range(5),2):
        compare([j]+[i]*m[i],1)
        compare([j]*m[j]+[i],m[j]-1)
    for i,j,k in combinations(range(5),3):
        compare([k,j,i],1)
    return nullspace(rows,120)

def twisted_actions():
    X=[0,0,0,0,1,2,0,0]
    Y=[0,0,0,0,2,3,0,0]
    L=[0]*6+[1,4]
    for g,b,p,q in product((0,1),(1,2,3),range(8),range(0,16,4)):
        V=[0]*6+[5-g,4*g+b]
        T=[0,0,1,4,0,8,p,64+q]
        yield [T,V,X,Y,L]

def screen(A,doubles=(0,0,0),even=False,retain=False):
    basis = exts(A,doubles)
    # Determine which independent tails move any top coordinate.
    mask = int.from_bytes([248 if even else 240]*15,'little')
    piv = {}
    for x in basis:
        while x & mask:
            h=(x & mask).bit_length()-1
            if h not in piv:
                piv[h]=x
                break
            x ^= piv[h]
    if len(span([z>>4 for y in piv.values() for z in parts(y)]))<4:
        return
    T,V,X,Y,L=A
    T2=[apply(T,x) for x in T]
    M0 = [*V,*X,*Y,*L]+([] if even else T2)
    N0 = [*V,*L,*T]
    best=0
    for bits in product([0,1],repeat=len(piv)):
        r=parts(add(*(v for b,v in zip(bits,piv.values()) if b)))
        if len(span(z>>4 for z in r))!=4:
            continue
        c=lambda i,j:r[cross(i,j)]
        n=N0+[c(0,1),c(0,4),c(1,4)]
        m=M0+[c(2,3),c(2,4),c(3,4)]+[c(i,1)^(0 if even else apply(T,c(i,0))) for i in (2,3,4)]
        dm,dn=len(span(m)),len(span(n))
        phiN=len(span(n+[r[0],r[1],r[4]]))
        phiM=len(span(m+[r[1] if even else r[0]^r[1]^apply(T,c(0,1)),r[2],r[3],r[4]]))
        steps = [len(span(n+[(c(2,i) if u else 0)^(c(3,i) if v else 0) for i in (0,1,4)]))-dn for u,v in ((1,0),(0,1),(1,1))]
        if min(steps)==0 or phiN>6 or dn>6:
            continue
        score=1+int(len(set(steps))==1)*4+int(dn==dm)*3+int(phiM==phiN+1)*3
        if score>best or (retain and score>=8):
            best=score
            yield score,(dm,dn,12-phiM,11-phiN,steps),r

def even_actions():
    X=[0,0,0,0,1,2,0,0]
    Y=[0,0,0,0,2,3,0,0]
    for tz,vz,vp,vq,l in product(range(4),range(2,4),range(4),range(4),(0,1)):
        T=[0,0,1,2,0,tz,4,8]
        V=[0,0,0,1,0,vz,vp,4+vq]
        L=[0]*6+([2,3] if not l else [3,1])
        yield [T,V,X,Y,L]

def actions():
    X=[0,0,0,0,1,2,0,0]
    Y=[0,0,0,0,2,3,0,0]
    for i,j in ((1,2),(2,1),(1,3),(3,1),(2,3),(3,2)):
        L=[0]*6+[i,j]
        V=[0]*6+[j,i^j]
        for p,q in product(range(16),repeat=2):
            T=[0,0,1,4,0,8,p,q]
            yield [T,V,X,Y,L]

if __name__=='__main__':
    from collections import Counter
    print('cyclic T; pivots in X/I = w,z,p,q')
    print(Counter(tuple(sorted(span(z>>4 for x in exts(A) for z in parts(x)))) for A in actions()))
    print('twisted T; pivots in X/[X,P] excluding the defining [v,t] relation')
    print(Counter(tuple(sorted(span(z&176 for x in twisted(A) for i,z in enumerate(parts(x)) if i!=5)))
                  for A in twisted_actions()))
    print('elementary T; best linear scores over central squares')
    print(Counter(max((s for s,k,r in screen(next(even_actions()),sq,True)),default=0)
                  for sq in product(range(4),repeat=3)))
