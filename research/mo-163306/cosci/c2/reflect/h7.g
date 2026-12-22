SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
st:=rec(groups:=0,cfg:=0,withc:=0,tests:=0,fails:=0,mn:=0,mnnewiso:=0);;
Scan:=function(n,ids,tmax)
 local id,P,ab,Ms,tt,tr,N,G,M,D,K,ZP,cs,c,hom,V,lam,ML,ok,H,i,x,t0,gens,f,phi;
 t0:=Runtime();
 for id in ids do
  if Runtime()-t0>tmax then Print("TIMECAP ",n," ",id,"\n"); return; fi;
  P:=SmallGroup(n,id); ab:=AbelianInvariants(P);
  if IsAbelian(P) or Length(ab)<3 or not ForAny(ab,x->x mod 4=0) or Length(ab)>5 then continue; fi;
  st.groups:=st.groups+1; ZP:=Centre(P);
  Ms:=EvKernelsToC4(P); tt:=EvTriples(P);
  for tr in tt[2] do
   N:=tr[1]; G:=tt[1]{tr[2]};
   for M in Ms do
    if ClosureGroup(M,N)<>P then continue; fi;
    st.cfg:=st.cfg+1; D:=Intersection(M,N);
    K:=ClosureGroup(M,FrattiniSubgroup(P));
    cs:=Filtered(AsList(ZP),y->y in N and y in K and not y in D and Order(y)=4 and not y in DerivedSubgroup(D));
    if cs=[] then continue; fi;
    st.withc:=st.withc+1; c:=cs[1];
    hom:=NaturalHomomorphismByNormalSubgroup(M,D); V:=Image(hom);
    gens:=GeneratorsOfGroup(V);
    for f in [[1,0],[0,1],[1,1]] do
     # lambda: V -> Z/2 via pcgs coordinates
     phi:=function(m) local v; v:=ExponentsOfPcElement(Pcgs(V),Image(hom,m)); return (f[1]*v[1]+f[2]*v[2]) mod 2; end;
     ML:=Subgroup(P,List(GeneratorsOfGroup(M),m->m*c^phi(m)));
     ML:=ClosureGroup(ML,D);
     st.tests:=st.tests+1;
     ok:=Size(ML)=Size(M) and IsNormal(P,ML) and Intersection(ML,N)=D and AbelianInvariants(P/ML)=[4] and IsElementaryAbelian(ML/D);
     H:=List(G,X->Intersection(X,M));
     for i in [1..3] do
      x:=First(GeneratorsOfGroup(H[i]),y->not y in D);
      if phi(x)=0 then ok:=ok and Intersection(G[i],ML)=H[i];
      else ok:=ok and Intersection(G[i],ML)=ClosureGroup(D,x*c); fi;
     od;
     if not ok then st.fails:=st.fails+1; Print("FAIL ",n," ",id,"\n"); fi;
     if IdGroup(M)=IdGroup(N) then st.mn:=st.mn+1; if IdGroup(ML)=IdGroup(N) and ML<>M then st.mnnewiso:=st.mnnewiso+1; fi; fi;
    od;
   od;
  od;
 od;
end;;
Scan(64,[1..267],100000);
Scan(128,[1..2328],400000);
Print("H7 LemmaT: groups ",st.groups," Case-2 configs ",st.cfg," with central order-4 c in (N cap K) minus D ",st.withc," lambda tests ",st.tests," failures ",st.fails," M~N tests ",st.mn," M^lambda~N too ",st.mnnewiso,"\n");
QUIT;
