# Brute-force screen of the linear algebra in the R2 repair (partial binary cell).
# R = F2^4 with basis y,z,zs,x4 (y,z,zs independent). Sigma/U = <p,q,r> (3-dim).
# For i in L with (c,e1)=(c(i),e1(i)): D_i p = c y, D_i q = c z + e1 Zb0, D_i r = c zs + e1 Zb1.
import itertools
def vec(bits): return tuple(bits)
def add(a,b): return tuple((x+y)%2 for x,y in zip(a,b))
def sc(s,a): return tuple((s*x)%2 for x in a)
Z4=(0,0,0,0); y=(1,0,0,0); z=(0,1,0,0); zs=(0,0,1,0)
allR=[tuple(v) for v in itertools.product([0,1],repeat=4)]
fails=0; stats={}
for Zb0 in allR:
  for Zb1 in allR:
    for pairs_name,pairs in [("indep",[(1,0),(0,1)]),("e1zero",[(1,0)]),("equal",[(1,1)])]:
      fixed=[]
      for ep,eq,er in itertools.product([0,1],repeat=3):
        ok=True
        for (c,e1) in pairs:
          out=add(add(sc(ep*c,y),sc(eq,add(sc(c,z),sc(e1,Zb0)))),sc(er,add(sc(c,zs),sc(e1,Zb1))))
          if out!=Z4: ok=False;break
        if ok: fixed.append((ep,eq,er))
      dim=len(fixed).bit_length()-1
      if pairs_name in ("indep","e1zero") and dim!=0: fails+=1
      if pairs_name=="equal":
        # if fixed is a hyperplane not containing p, check Zb0=z+eps*y, Zb1=zs+delta*y
        if dim==2 and (1,0,0) not in fixed:
          for eps in [0,1]:
            if (eps,1,0) in fixed and Zb0!=add(z,sc(eps,y)): fails+=1
          for de in [0,1]:
            if (de,0,1) in fixed and Zb1!=add(zs,sc(de,y)): fails+=1
          stats[dim]=stats.get(dim,0)+1
        if dim>2: fails+=1
print("hyperplane cases",stats,"failures",fails)
