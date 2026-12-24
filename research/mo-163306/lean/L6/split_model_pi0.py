import collections
import itertools, sys
def span(vecs):
    S={0}
    for v in vecs:
        if v not in S: S|={s^v for s in S}
    return frozenset(S)
def subspaces(n):
    out=set()
    for k in range(n+1):
        for comb in itertools.combinations(range(1,2**n),k):
            out.add(span(comb))
    return list(out)
def ssum(A,B): return span(list(A)+list(B))
SUBY={2:subspaces(2),3:subspaces(3)}
SUBV=subspaces(3)
# Vbar basis bits: p=1,q=2,u=4 ; Y+ basis y_p=1,y_q=2,z=4 (if z notin Y) else z in {1,2,3}
lines=[(1,0),(0,1),(1,1)]
survivors=[];INJ=[]
for zcase in ['out',1,2,3]:
  yp,yq=1,2
  z = 4 if zcase=='out' else zcase
  ny = 3 if zcase=='out' else 2
  for a1,d1 in itertools.product((0,1),repeat=2):
    eps=1^a1^d1
    for sg in itertools.product((0,1),repeat=2):
      for st in itertools.product((0,1),repeat=2):
        def sig(s,e): return (s[0]*e[0])^(s[1]*e[1])
        def lam_g(x): return yp if x&1 else 0
        def lam_h(x): return yq if x&2 else 0
        def alpha(x):
            r=0
            if x&1: r^= (yp if a1 else 0)^yq
            if x&2: r^= yp^(yq if d1 else 0)
            if x&4: r^= z
            return r
        def dbl(x):
            return (yp if x&1 else 0)^(yq if x&2 else 0)
        def Zop(e): return (yq if e[0] else 0)^(yp if e[1] else 0)^(z if sig(sg,e) else 0)
        def Dop(e):
            r=(yp if e[0] else 0)^(yq if e[1] else 0)
            if eps: r^=(yq if e[0] else 0)^(yp if e[1] else 0)
            if sig(st,e): r^=z
            return r
        ok=all(Zop(e) and Dop(e) and (Zop(e)^Dop(e)) for e in lines)
        if not ok: continue
        INJ.append((zcase,a1,d1,sg,st))
        data=[]
        for e in lines:
            vec=lambda E1,E2,U: E1|(E2<<1)|(U<<2)
            two=vec(e[0],e[1],0)
            Dg=vec(e[0],0,sig(sg,e)); Dh=vec(0,e[1],sig(sg,e))
            Al=vec((a1*e[0])^e[1], e[0]^(d1*e[1]), sig(st,e))
            Eb=span([two,Dg,Dh,Al]); Ebp=span([Dg,Dh,Al])
            def img(S): return span([f(x) for x in S for f in (lam_g,lam_h,alpha)])
            SQ=ssum(span([Zop(e),Dop(e)]),img(Eb))
            SK=span([dbl(x) for x in Eb])
            SG3=ssum(span([Zop(e)]),img(Ebp))
            data.append(dict(Eb=Eb,Ebp=Ebp,SQ=SQ,SK=SK,SG3=SG3,SQK=ssum(SQ,SK),SP2=span([dbl(x) for x in Ebp])))
        def eqtest(key,X):
            sizes=[len(ssum(d[key],X)) for d in data]
            return len(set(sizes))==1
        def desc(key,X):
            return all(d[key]<=X for d in data)
        SY=SUBY[ny]
        Qs=[Q for Q in SY if eqtest('SQ',Q) and not desc('SQ',Q)]
        Ks=[K for K in SY if eqtest('SK',K) and not desc('SK',K)]
        found=None
        for Q in Qs:
          G3s=[G for G in SY if G<=Q and eqtest('SG3',G) and not desc('SG3',G)]
          if not G3s: continue
          for K in Ks:
            QKs=[X for X in SY if Q<=X and K<=X and eqtest('SQK',X) and not desc('SQK',X)]
            if not QKs: continue
            Pis=[Pi for Pi in SUBV if all(lam_g(x) in Q and lam_h(x) in Q and alpha(x) in Q and dbl(x) in K for x in Pi) and eqtest('Eb',Pi)]
            for Pi in [p for p in Pis if p==frozenset({0})]:
              for Nt in SUBV:
                if not Nt<=Pi or not eqtest('Ebp',Nt): continue
                for G in G3s:
                  if all(lam_g(x) in G and lam_h(x) in G and alpha(x) in G for x in Nt):
                    P2s=[X for X in SY if all(dbl(x) in X for x in Nt) and X<=K and eqtest('SP2',X) and not desc('SP2',X)]
                    if P2s: found=(sorted(Q),sorted(K),sorted(Pi),sorted(Nt),sorted(G)); break
                if found: break
              if found: break
            if found: break
          if found: break
        if found: survivors.append((zcase,a1,d1,sg,st,found))
print('inj',collections.Counter(x[0] for x in INJ)); print('surv',collections.Counter(x[0] for x in survivors)); [print(s[:5]) for s in survivors if s[0]!='out']
import collections; print(collections.Counter((s[0],s[3],s[4]) for s in survivors)); [print(s) for s in survivors[:6]]



