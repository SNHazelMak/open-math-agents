# T2 verifier: independent local checks of Section 2 (inequality (4), Z2(B)<=C_B(E))
# and Section 3 (E^{Aut P} fixes Z(P)[2^a] when 2^a < exp(P/P')).
SizeScreen([200,40]);;
Lg:=n->LogInt(n,2);;
cnt:=rec(groups:=0,bs:=0,elig:=0,notelig:=0,notelig_bad:=0,eq:=0,fixtests:=0);;
Zk:=function(G,k) local i,Q,hom,K; K:=TrivialSubgroup(G); for i in [1..k] do hom:=NaturalHomomorphismByNormalSubgroup(G,K); K:=PreImage(hom,Centre(Image(hom))); od; return K; end;;
Fail:=function(msg,data) Print("FAIL ",msg," ",data,"\n"); Error("stop"); end;;

ShiftGroup:=function(P,S)
  local gs,L,i,s,imgs,hom;
  gs:=MinimalGeneratingSet(P); L:=[];
  for i in [1..Length(gs)] do
    for s in MinimalGeneratingSet(S) do
      imgs:=ShallowCopy(gs); imgs[i]:=gs[i]*s;
      hom:=GroupHomomorphismByImages(P,P,gs,imgs);
      if hom=fail or not IsBijective(hom) then Fail("shift",[IdGroup(P)]); fi;
      Add(L,hom);
    od;
  od;
  return L;
end;;

CheckB:=function(P,B,Egens,Inn,id)
  local iso,Bp,E,I,CE,H,h,t,m,d,s,Z2B,vB,dB,rhs,lam,VS,actsS,cond,Ssub,gensS;
  iso:=IsomorphismPcGroup(B); Bp:=Image(iso);
  E:=Subgroup(Bp,List(Egens,x->Image(iso,x)));
  I:=Image(iso,Inn);
  d:=Length(MinimalGeneratingSet(P));
  Ssub:=Intersection(Omega(Centre(P),2,1),FrattiniSubgroup(P)); s:=Lg(Size(Ssub));
  m:=d*s;
  if not (IsElementaryAbelian(E) and Size(E)=2^m and IsNormal(Bp,E)) then Fail("E",[id]); fi;
  CE:=Centralizer(Bp,E);
  if not IsSubgroup(CE,I) then Fail("inner",[id]); fi;
  h:=Lg(Index(Bp,CE)); t:=Lg(Size(Intersection(E,Centre(Bp))));
  if m>t*2^h then Fail("m<=t2^h",[id,m,t,h]); fi;
  gensS:=GeneratorsOfGroup(Ssub);
  actsS:=ForAny(GeneratorsOfGroup(B),b->ForAny(gensS,z->Image(b,z)<>z));
  cond:=(t<Minimum(d,s)) or (t=s and s<d and actsS);
  Z2B:=Zk(Bp,2);
  # UpperCentralSeries is descending ending in trivial: [...,Z2,Z1,1]
  if not IsSubgroup(Z2B,Centre(Bp)) then Fail("ucs",[id]); fi;
  cnt.bs:=cnt.bs+1;
  if not cond then
    cnt.notelig:=cnt.notelig+1;
    if not IsSubgroup(CE,Z2B) then cnt.notelig_bad:=cnt.notelig_bad+1; fi;
    return;
  fi;
  cnt.elig:=cnt.elig+1;
  if not IsSubgroup(CE,Z2B) then Fail("Z2(B)<=C_B(E)",[id,Size(B)]); fi;
  vB:=Lg(Index(Bp,Z2B)); dB:=Length(MinimalGeneratingSet(Bp));
  lam:=Lg(Size(P)/Size(UpperCentralSeries(P)[Maximum(1,Length(UpperCentralSeries(P))-3)]));
  if Length(UpperCentralSeries(P))<=4 then lam:=0; fi;
  rhs:=h+Maximum(0,m-t*(1+Minimum(h,dB)))+lam;
  if vB<rhs then Fail("(4)",[id,Size(B),m,t,h,dB,lam,vB]); fi;
  if vB=rhs then cnt.eq:=cnt.eq+1; fi;
end;;

CheckFix:=function(P,A,Egens,id)
  local Ep,Zc,iso,F,Cen,ex,a,Za,f,z;
  # E^{Aut P}: elements of E commuting with all of A.
  ex:=Maximum(AbelianInvariants(P));
  iso:=IsomorphismPermGroup(A);
  F:=Subgroup(Image(iso),List(Egens,x->Image(iso,x)));
  Cen:=Intersection(F,Centralizer(Image(iso),Image(iso)));
  for a in [1..Lg(ex)-1] do
    Za:=Omega(Centre(P),2,a);
    for f in GeneratorsOfGroup(Cen) do
      for z in GeneratorsOfGroup(Za) do
        if Image(PreImagesRepresentative(iso,f),z)<>z then Fail("E^B fixes Z[2^a]",[id,a]); fi;
      od;
    od;
    cnt.fixtests:=cnt.fixtests+1;
  od;
end;;

Run:=function(P)
  local S,A,Egens,Inn,EI,Bs,B,id,syl;
  if IsCyclic(P) then return; fi;
  S:=Intersection(Omega(Centre(P),2,1),FrattiniSubgroup(P));
  if Size(S)=1 then return; fi;
  id:=IdGroup(P);
  A:=AutomorphismGroup(P);
  Egens:=ShiftGroup(P,S);
  Inn:=InnerAutomorphismsAutomorphismGroup(A);
  EI:=ClosureGroup(Inn,Egens);
  if not IsPGroup(EI) then Fail("EI",[id]); fi;
  cnt.groups:=cnt.groups+1;
  syl:=SylowSubgroup(A,2);
  if not IsSubgroup(syl,EI) then Fail("syl",[id]); fi;
  Bs:=[EI,syl];
  for B in Bs do CheckB(P,B,Egens,Inn,id); od;
  CheckFix(P,A,Egens,id);
end;;

for n in [] do
  for i in [1..NrSmallGroups(n)] do Run(SmallGroup(n,i)); od;
  Print("through ",n,": ",cnt,"\n");
od;
for i in Filtered([1..NrSmallGroups(128)],i->i mod 9=4) do Run(SmallGroup(128,i)); if i mod 180=4 then Print("128 upto ",i,": ",cnt,"\n"); fi; od;
Print("128 i mod 9 = 4: ",cnt,"\n");
Print("T2 VER1 LOCAL DONE\n");
QUIT;



