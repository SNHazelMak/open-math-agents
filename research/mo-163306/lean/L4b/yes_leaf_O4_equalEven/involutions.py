"""Involutions and the subgroup they generate, using just the 32 even X-cosets."""
from actions import apply, span, cross, even_actions, screen, product

def profile(A,sq,r):
    dbl = [0]*5+list(sq)
    T = A[0]
    actions = [[apply(T,x) for x in T]]+A[1:]
    def plus(x,y):
        return x^y^apply(dbl,x&y)
    def delta(g,x):
        return apply(actions[g],x)
    def act(g,x):
        return plus(x,delta(g,x))
    def comm(i,j):
        x = r[cross(i,j)]
        return x if j else apply(T,x)^apply(dbl,x)
    # Powers and commutators in the quotient by Omega_1(X).
    theta=[[apply(dbl,comm(i,j) if i!=j else r[i]) for j in range(i+1)] for i in range(5)]
    mul=[[0]*32 for _ in range(32)]
    for u in range(1,32):
        i=u.bit_length()-1
        for v in range(1,32):
            j=v.bit_length()-1
            mul[u][v]=mul[u^(1<<i)][v]^mul[1<<i][v^(1<<j)]^(theta[i][j] if i>=j else 0)
    weights=[0]*5
    inds=[{}, {}, {}, {}, {}]
    tails=[[],[],[],[],[]]
    def insert(k,x,t):
        rows=inds[k]
        for y,_ in rows.values():
            tails[k].append(mul[y][x]^mul[x][y])
        while x:
            i=x.bit_length()
            if i not in rows:
                rows[i]=(x,t)
                return
            y,v=rows[i]
            t^=v^mul[x][y]
            x^=y
        tails[k].append(t)
    for w in range(32):
        word=[i for i in range(5) if w>>i&1]
        power=0
        for n,i in enumerate(word):
            c=0
            for j in word[:n]:
                c=plus(act(j,c),comm(i,j))
            power=plus(plus(power,r[i]),act(i,c))
        if power>=16:
            continue
        piv={}
        solutions=[]
        for j in range(8):
            u=1<<j
            val=dbl[j]
            for i in word:
                val^=delta(i,u)
            while val:
                h=val.bit_length()
                if h not in piv:
                    piv[h]=(val,u)
                    break
                a,b=piv[h]; val^=a; u^=b
            if not val:
                solutions.append(apply(dbl,u))
        u=0
        while power:
            if power.bit_length() not in piv:
                break
            a,b=piv[power.bit_length()]; power^=a; u^=b
        if power:
            continue
        line=w>>2&3
        for k,ok in enumerate((not w&1,not line,line in (0,1),line in (0,2),line in (0,3))):
            if ok:
                insert(k,w,apply(dbl,u))
                tails[k].extend(solutions)
                weights[k]+=2**len(solutions)
    om=[2**(8-len(span(sq))+len(inds[k])+len(span(tails[k]))) for k in range(5)]
    return om,weights

if __name__=='__main__':
    from collections import Counter
    A=next(even_actions())
    h=Counter()
    for sq in product((2,3),range(2,4),range(4)):
        for s,f,r in screen(A,sq,True,True):
            if s!=11:
                continue
            om,iv=profile(A,sq,r)
            key=(om[0]==om[1],len(set(om[2:])),iv[0]==iv[1],len(set(iv[2:])))
            if not h[key]:
                print(key,sq,r,om,iv)
            h[key]+=1
    print(h)
