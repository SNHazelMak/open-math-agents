"""Exact class/order counts for the marked top sections, independent of GAP."""
from collections import Counter
from itertools import product
import numpy as np
from search import PAIRS, SEED, lin


def tops(shift):
    m = [x | (((x & shift).bit_count() % 2) << 4) for x in range(8)]
    n = [x + 8*j for x in (0,7) for j in range(4)]
    return [m,n]+[n+[x^i for x in n] for i in (1,2,4)]


class Profile:
    def __init__(self,p,centre=2):
        self.centre=centre
        self.layer=1<<len(p[0])
        self.size=self.layer<<centre
        self.q = [lin(p[0],x) for x in range(self.layer)]
        def add(a,b):
            return a^b^self.q[(a&b)>>centre]
        self.add=add
        delta=[]
        for i,row in enumerate(p[1:5]):
            delta.append([lin(row,l)^((self.size>>1) if i==3 and l&(self.layer>>2) else 0)
                          for l in range(self.layer)])
        def act(e,x):
            for i in range(3):
                if x>>i&1:e=add(e,delta[i][e>>centre])
            for _ in range(x>>3):
                e=add(e,delta[3][e>>centre])
            return e
        def mul(x,y):
            e=0
            for i in range(3):
                if not y>>i&1:continue
                e=act(e,1<<i)
                for r in range(x>>3):
                    e=add(e,act(p[11+i]<<centre,r<<3))
                for j in range(i+1,3):
                    if x>>j&1:
                        a=p[8+PAIRS.index((i,j))]<<centre
                        e=add(e,act(a,x&(-2<<j)))
                if x>>i&1:
                    e=add(e,act(p[5+i]<<centre,x&(-2<<i)))
                x^=1<<i
            return act(e,y&24)
        mult=[[mul(x,y) for y in range(32)] for x in range(32)]
        self.sq=[mult[x][x] for x in range(32)]
        self.comm=np.array([[add(mult[x][y],mult[y][x]^self.q[mult[y][x]>>centre])
                             for y in range(32)] for x in range(32)])
        self.diff=np.array([[add(act(l<<centre,x),(l<<centre)^self.q[l]) for l in range(self.layer)]
                            for x in range(32)])
        self.contains=np.zeros((32,self.size),dtype=bool)
        self.contains[np.arange(32)[:,None],self.diff]=True
        self.ker=np.sum(self.diff==0,axis=1)
        # In this family all commutators with E are in <u,Z>, of exponent 2.
        self.base=np.array([[add(self.sq[x],self.q[l]^int(self.diff[x,l]))
                              for l in range(self.layer)] for x in range(32)])
        self.fourth=np.array([self.q[l]^self.diff[16,l] for l in range(self.layer)])
        self.wedge=np.array([[sum((((x>>i&1)&(y>>j&1))^((x>>j&1)&(y>>i&1)))<<k
                                for k,(i,j) in enumerate(PAIRS+[(i,3) for i in range(3)]))
                              for y in range(16)] for x in range(16)])

    def classes(self,h,tw=(0,)*6):
        x=np.array(h)
        twtable=np.array([lin(tw,i) for i in range(64)])
        comm=self.comm[np.ix_(x,x)]^twtable[self.wedge[np.ix_(x&15,x&15)]]
        val=comm[:,:,None]^self.diff[x][None,:,:]
        good=self.contains[x[:,None,None],val]
        den=good.sum(axis=1)*self.ker[x,None]
        return (len(x)*self.layer)//den

    def orders(self,h,tt=(0,)*7):
        x=np.array(h)
        off=np.array([lin(tt,u&7)^lin(tt[3:6],sum(((u>>i&1)&(u>>j&1))<<k
                      for k,(i,j) in enumerate(PAIRS)))^(tt[6] if u&16 else 0) for u in h])
        sq=self.base[x]^off[:,None]
        fourth=self.fourth[sq>>self.centre]
        odd=(x&8)!=0
        fourth[odd]^=tt[6]
        return np.where(fourth!=0,8,np.where((sq!=0)|odd[:,None],4,2))

    def hist(self,h,tt=(0,)*7,vt=(0,)*3):
        classes=self.classes(h,tuple(tt[3:6])+tuple(vt))
        orders=self.orders(h,tt)
        c=Counter(zip(orders.ravel().tolist(),classes.ravel().tolist()))
        return {k:(v<<self.centre)//k[1]-int(k==(2,1)) for k,v in sorted(c.items())}


if __name__=='__main__':
    for p,tails in [(SEED,(0,)*7),(SEED[:5]+(38,0,0,40,36,0,7,1,12),(0,)*6+(3,))]:
        obj=Profile(p)
        for h in tops(2):
            print(obj.hist(h,tails))
