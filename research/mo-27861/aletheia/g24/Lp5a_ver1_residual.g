Read("../screenlib.g");; ScreenSelfTest();; Read("Lp5a_lib.g");;
vResidual:=function(P)
  local p,A,iso,Y,S,F,Q,q,T,D,E,M,l,g,u,ker,next,B,y,cen,orders,C,I,sub,L,
        n,h,choices,ps,ts,cx,gx,a,r;
  p:=PrimePGroup(P); D:=Lp5aData(P); S:=Omega(Centre(P),p,1); F:=FrattiniSubgroup(P);
  a:=EaRank(P,p,infinity); r:=D.r;
  A:=AutomorphismGroup(P); iso:=IsomorphismPcGroup(A); Y:=Image(iso);
  Print("case ",IdGroup(P)," class ",NilpotencyClassOfGroup(P)," [a,ap,b,order A,Z] ",
        [a,EaRank(Y,p,infinity),D.aI+(D.d-D.s)*r-D.rI,Size(Y),AbelianInvariants(Centre(P))]," ",D,"\n");
  if not IsPGroup(Y) or D.s<>0 then ScreenFail("bad target"); fi;
  sub:=List(ConjugacyClassesSubgroups(LatticeByCyclicExtension(P,IsElementaryAbelian)),Representative);
  for M in Filtered(sub,G->Size(G)=p^a) do
    if not IsNormal(P,M) then
      Print("non-normal maximum\n"); continue;
    fi;
    choices:=Filtered(MaximalSubgroups(M),H->IsSubgroup(H,S) and IsNormal(P,H));
    Print("normal M, t=",LogInt(Index(ClosureGroup(F,M),F),p)," #choices ",Length(choices),"\n");
    for L in choices do
      # GAP generators of the group fixing each coset and each element of L.
      # Count its subgroup fixing M pointwise to obtain d0.
      l:=LogInt(Size(L),p); gx:=MinimalGeneratingSet(P);
      ps:=List(gx,x->RightCoset(L,x));
      ts:=G->List(GeneratorsOfGroup(G),y->PreImagesRepresentative(iso,y));
      ker:=Y;
      for cx in ps do
        ker:=Stabilizer(ker,Set(AsList(cx)),GeneratorsOfGroup(ker),ts(ker),OnSets);
      od;
      for g in GeneratorsOfGroup(L) do
        ker:=Stabilizer(ker,g,GeneratorsOfGroup(ker),ts(ker),OnPoints);
      od;
      next:=ker;
      for g in GeneratorsOfGroup(M) do
        next:=Stabilizer(next,g,GeneratorsOfGroup(next),ts(next),OnPoints);
      od;
      h:=LogInt(Size(next),p)-l+r; u:=r-LogInt(Index(ker,next),p);
      Print("normal case [d0,d1,h,rank U,gain] ",[LogInt(Size(next),p),LogInt(Size(ker),p),h,u,h-1-u],"\n");
    od;
  od;
  q:=NaturalHomomorphismByNormalSubgroup(P,Centre(P)); Q:=Image(q);
  sub:=List(ConjugacyClassesSubgroups(LatticeByCyclicExtension(Q,IsElementaryAbelian)),Representative);
  gx:=MinimalGeneratingSet(P); C:=TrivialSubgroup(Y);
  for n in [1..Length(gx)] do
    for g in GeneratorsOfGroup(S) do
      ps:=ShallowCopy(gx); ps[n]:=ps[n]*g;
      y:=GroupHomomorphismByImages(P,P,gx,ps);
      C:=ClosureGroup(C,Image(iso,y));
    od;
  od;
  for E in Filtered(sub,G->Size(G)=p^D.aI) do
    T:=PreImage(q,E);
    I:=Subgroup(Y,List(GeneratorsOfGroup(T),x->Image(iso,InnerAutomorphism(P,x))));
    B:=ClosureGroup(C,I);
    if not IsElementaryAbelian(B) or Size(B)<>p^(D.aI+D.d*r-D.rI) then ScreenFail("wrong product"); fi;
    cen:=Centralizer(Y,B); orders:=Number(AsList(cen),x->x^p=One(Y));
    Print("[|C|,|I|,|B|,|cent|,#cent elements killed by p] ",
          [Size(C),Size(I),Size(B),Size(cen),orders]," maximal ",orders=Size(B),"\n");
  od;
end;;
Read("../g22/Lpg3_ids.g");;
vSearch:=function(P)
  local D,a,p;
  if IsAbelian(P) or NilpotencyClassOfGroup(P)<3 or not IsCyclic(Centre(P)) then return; fi;
  D:=Lp5aData(P); p:=D.p; a:=EaRank(P,p,infinity);
  if D.aI+D.d*D.r-D.rI<=a then vResidual(P); fi;
end;;
for b in LPG3_IDS do
  for i in b[2] do vSearch(SmallGroup(b[1],i)); od;
od;
ScreenPass();
