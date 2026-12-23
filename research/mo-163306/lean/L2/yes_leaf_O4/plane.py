"""The strict model at 16384 with joint D,E action onto R x R."""
from itertools import product
from collections import Counter
from module import span


def dot(v,w):
    return (v&w).bit_count() % 2


def D(x):
    return (x >> 1) & 3


def E(x):
    return (x >> 3) & 3


def data(mask,extra=1):
    # I/R bits = (u, D(i), E(i)); [d,t]=w+b and [e,t]=c.
    T = [(i&1) + 2*dot(mask,i>>1) for i in range(64)]
    a,beta,p,q = [(extra>>i)&1 for i in range(4)]
    def op(i):
        result = []
        for h in range(32):
            if T[h] != i:
                continue
            for k in range(4):
                f = (k<<3) | ((p*(i+1))<<1) | ((D(h) ^ (a*(i+1)))&1)
                g = ((k^beta*(i+1))<<1) | ((q*(i+1))<<3) | (E(h)&1)
                if T[f] == D(h)^(a*(i+1)) and T[g] == E(h):
                    result.append((h,f,g))
        return result
    pairs = list(product(op(1),op(2)))
    for b,c,z in product(range(32),repeat=3):
        if T[z] != E(b)^D(c):
            continue
        s, h = (D(z)<<3)|(D(b)&1), (E(z)<<1)|(E(c)&1)
        if T[s] != D(b) or T[h] != E(c):
            continue
        if not dot(mask,T[b]|T[c]<<2):
            continue
        b,z,s,h=b+32*a,z+32*beta,s+32*p,h+32*q
        n0 = span([b,c,z])
        pn0 = span([b,c,z,s,h])
        if len(n0)<4 or len(pn0)>16:
            continue
        for (x,f,g),(y,j,k) in pairs:
            if any(a in pn0 and b1 in pn0 for a,b1 in [(f,g),(j,k),(f^j,g^k)]):
                continue
            m = span([f,g,j,k,z])
            pm = span(m|{s,h})
            if len(span(pm|pn0|{x,y}))<64:
                continue
            line = [(x,f,g),(y,j,k),(x^y,f^j,g^k)]
            ab = tuple(len(span(n0|set(col))) for col in line)
            ph = tuple(len(span(pn0|set(col))) for col in line)
            r = [mask,x,y,f,j,g,k,b,c,z,s,h]
            yield (len(m),len(n0),len(pm),2*len(pn0),ab,ph),r


if __name__=='__main__':
    ct = Counter()
    reps = {}
    for mask in range(1,16):
        for k,r in data(mask):
            m,n,pm,pn,a,b = k
            score = (m==n,pm==pn,len(set(a))==1,len(set(b))==1)
            ct[score]+=1
            reps.setdefault(score,(k,r))
    for k,v in sorted(ct.items(),reverse=True):
        print(k,v,reps[k])
