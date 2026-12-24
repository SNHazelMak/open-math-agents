"""Binary degree-two layer search. Columns are T=t^2, f, r, s, p, q."""
from itertools import combinations, product
from functools import reduce, cache
from operator import xor

def total(xs):
    return reduce(xor, xs, 0)

def span(basis):
    out = [0]
    for v in basis:
        if v not in out:
            out += [x ^ v for x in out]
    return tuple(sorted(out))

def bits(x):
    return [i for i in range(x.bit_length()) if (x>>i)&1]

def matrix(columns):
    return tuple(total(columns[i] for i in bits(x)) for x in range(1<<len(columns)))

base = [[1,0,1,0,0,2],[2,0,0,2,0,0],[0,0,0,0,3,0],[0,1,0,0,0,2],[1,0,0,0,0,0]]
sq = [0,0,0,3,3,0]
slots = [(i,i) for i in range(5)] + list(combinations(range(5),2))
tops = [1,2,4,8,16]
groups = [[1,2,4,16],[7,8,16],[7,8,16,1],[7,8,16,2],[7,8,16,4]]
seed = [16,4,0,1,0,44,36,52,0,0,32,0,4,0,2]

def equations(action,squares,extra):
    eq = []
    def add(terms, constant=0):
        for bit in (0,1):
            row = total(1<<(6*slots.index(tuple(sorted(pair)))+k)
                        for coeff,pair in terms for k,x in enumerate(coeff) if x>>bit&1)
            eq.append(row | (((constant>>bit)&1)<<90))
    for i in range(5):
        add([(action[i],(i,i))])
        for j in range(5):
            if i!=j:
                add([(action[j],(i,i)),([a^b for a,b in zip(squares,action[i])],(i,j))])
    for i,j,k in combinations(range(5),3):
        add([(action[i],(j,k)),(action[j],(i,k)),(action[k],(i,j))])
    for i in range(15):
        eq.append((1<<(6*i)) | (int(i==3)<<90))
    for i,v in [(3,1)]+extra:
        for k in range(6):
            eq.append((1<<(6*i+k)) | (((v>>k)&1)<<90))
    return eq

def solve(eq):
    eq = list(eq)
    pivots = {}
    for i in range(90):
        r = next((r for r in eq if r>>i&1),None)
        if r is not None:
            eq.remove(r)
            eq = [q^r if q>>i&1 else q for q in eq]
            pivots = {j:q^r if q>>i&1 else q for j,q in pivots.items()}
            pivots[i] = r
    if any(eq):
        return []
    return [total(1<<j for j,q in pivots.items() if q>>i&1) ^ (1<<i if i!=90 else 0)
            for i in [90]+[k for k in range(90) if k not in pivots]]

def decode(word):
    return [(word>>(6*i))&63 for i in range(15)]

def mon(x):
    return total(1<<k for k,(i,j) in enumerate(slots) if x>>i&1 and x>>j&1)

def zeros(action,squares):
    L = matrix(squares)
    actions = [matrix(row) for row in action]
    return [tuple(L[w]^total(actions[i][w] for i in bits(x)) for w in range(64)) for x in range(32)]

def point(x):
    return (x&3) ^ (3 if x&4 else 0)

def tables(sol):
    return {x:[total(decode(w)[i] for i in bits(mon(x))) for w in sol] for x in range(32)}

def derived(q,basis):
    return span(q[x]^q[y]^q[x^y] for x,y in combinations(basis,2))

def counts(q,roots):
    options = [{0} for _ in range(4)]
    for x in range(1,24):
        if x&8 or q[x]: continue
        j = point(x)
        num = len(set(roots[x]))
        options[j] = {v+t for t in ([4//num,0] if num<4 else [1]) for v in options[j]}
    return options[1]&options[2]&options[3]-{0}

def square_tail(x,word,A,L):
    """Collect (top(x))^2 in the pc presentation, before adding central tails."""
    v,w,z = x,0,0
    for i in bits(x):
        z ^= A[i][w]
        for j in reversed(bits(v)):
            if j<i: break
            b = word[slots.index((i,j))]
            z ^= L[b&w] ^ total(A[k][b] for k in bits(v) if k>j)
            w ^= b
        v ^= 1<<i
    return w,z

def selector(word,zs,roots,A,L):
    # M is cut out by t exponent + 2*b exponent = 0, hence T-coordinate b.
    active = [x for x in zs if len(set(roots[x][::2]))<4]
    choices = [total(1<<i for i,x in enumerate(active) if mon(x)>>j&1) for j in range(15)]
    support = span(choices)
    original = {x:square_tail(x,word,A,L)[1] for x in active}
    for col1,col2 in product(support,repeat=2):
        changes = {x:((col1>>i)&1) | (((col2>>i)&1)<<1) for i,x in enumerate(active)}
        cnt = [4*L[::2].count(0),4*L.count(0),0,0,0]
        for x in zs:
            val = original.get(x,0)^changes.get(x,0)
            cnt[0] += 4*roots[x][((x>>1)&1)::2].count(val)
            cnt[1+point(x)] += 4*roots[x].count(val)
        if cnt[0]==cnt[1] and cnt[2]==cnt[3]==cnt[4] and cnt[2]>0:
            shifts = [0]*15
            for bit,goal in enumerate((col1,col2)):
                if not goal: continue
                for r in range(1,16):
                    subset = next((s for s in combinations(range(15),r) if total(choices[j] for j in s)==goal),None)
                    if subset:
                        for j in subset: shifts[j] ^= 1<<bit
                        break
            yield cnt,shifts

@cache
def profile(w,idx,action,squares):
    basis = groups[idx]
    elements = span(basis)
    q = [total(w[i] for i in bits(mon(x))) for x in range(32)]
    d = derived(q,basis)
    phi = span(q[x] for x in elements)
    A = [matrix(row) for row in action]
    L = matrix(squares)
    comm = lambda x,y: total(A[k][y] for k in bits(x))
    cen = [x for x in elements if all(not comm(x,y) for y in d)]
    rad = [x for x in elements if all(not (q[x]^q[y]^q[x^y]) for y in basis)]
    return (len(d),len(phi),len(set(L[y] for y in d)),len(set(L[y] for y in phi)),
            len(span(comm(x,y) for x in basis for y in d)),len(cen),len(rad),sum(bool(L[q[x]]) for x in elements))

if __name__ == '__main__':
    assert not any((r&(sum(v<<(6*i) for i,v in enumerate(seed)) | (1<<90))).bit_count()%2 for r in equations(base,sq,[]))
    assert len(solve(equations(base,sq,[]))) == 17
