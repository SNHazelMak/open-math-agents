SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Check2 := function(test)
  if not test then Error("review assertion failed"); fi;
end;;

# Pull back kernels independently of the draft's epimorphism tuples.
QuotientKernels2 := function(P,T)
  local f;
  f := NaturalHomomorphismByNormalSubgroup(P,DerivedSubgroup(P));
  return List(GQuotients(Image(f),T),q->PreImage(f,Kernel(q)));
end;;

SmallControls2 := function(U)
  local H,S,c,P,N,gs,M,F,ms,moved,tot,h,B,z,V,D,p;
  H := SmallGroup(48,31);
  tot := 0; moved := 0;
  for h in AllHomomorphismClasses(H,AutomorphismGroup(U)) do
    S := SemidirectProduct(H,h,U);
    p := Embedding(S,1);
    c := Image(p,First(H,x->Order(x)=3));
    V := Image(p,DerivedSubgroup(H));
    z := Image(p,First(Centre(H),x->Order(x)=4));
    B := Image(Embedding(S,2));
    P := SylowSubgroup(S,2); N := ClosureGroup(B,z);
    Check2(IsNormal(S,P) and Index(S,P)=3 and N^c=N);
    gs := Filtered(MaximalSubgroups(P),G->IsSubset(G,N));
    Check2(Length(gs)=3 and Length(Set(gs,IdGroup))=1 and ForAll(gs,G->G^c<>G and G^c in gs));
    Check2((z^2 in Centralizer(P,B))=(z^2 in Centralizer(P,ClosureGroup(B,V))));
    if IsSubset(DerivedSubgroup(N),CommutatorSubgroup(B,V)) then
      Check2(DerivedSubgroup(P)=DerivedSubgroup(N));
    fi;
    ms := QuotientKernels2(P,CyclicGroup(4));
    for M in ms do
      tot := tot+1;
      F := NaturalHomomorphismByNormalSubgroup(P,M);
      Check2((M^c=M)=ForAll(GeneratorsOfGroup(P),x->Image(F,x)=Image(F,x^c)));
      if ClosureGroup(M,N)=P then
        D := Intersection(M,N);
        if ForAll(GeneratorsOfGroup(D),x->x^c=x) then
          Check2(ForAll(GeneratorsOfGroup(N),x->x^c=x));
        fi;
        if M^c<>M then
          moved := moved+1;
          Check2(Length(Set([M,M^c,M^(c^2)]))=3 and ClosureGroup(M^c,N)=P);
        fi;
        Check2(IdGroup(M)<>IdGroup(N));
      fi;
    od;
  od;
  Print("Split order ",16*Size(U)," C4 kernels ",tot," moved transverse ",moved,"\n");
end;;

WreathControls2 := function(X)
  local V,P,D,ms,ns,a,ratios;
  V := Group((1,2)(3,4),(1,3)(2,4));
  P := Image(IsomorphismPcGroup(WreathProduct(Image(IsomorphismPermGroup(X)),V)));
  Check2(Size(P)=4*Size(X)^4);
  a := Size(X)/Size(DerivedSubgroup(X));
  D := DerivedSubgroup(P);
  ms := QuotientKernels2(P,CyclicGroup(4));
  ns := QuotientKernels2(P,ElementaryAbelianGroup(4));
  Check2(Length(ms)>0 and Length(ns)>0);
  Check2(ForAll(ms,M->Index(D,DerivedSubgroup(M))=4 and RankPGroup(M)<=RankPGroup(X)+4));
  ratios := Collected(List(ns,N->Index(D,DerivedSubgroup(N))));
  Check2(ForAll(ratios,k->k[1] in [a^3,2*a,8,16] and k[1]>=8));
  Print("Wreath X=",IdGroup(X)," |P|=",Size(P)," M count=",Length(ms)," N index histogram=",ratios,"\n");
end;;

CubeControls2 := function(H)
  local P,N,E,t;
  P := DirectProduct(H,H,H);
  for E in MaximalSubgroups(H) do
    t := First(H,x->not x in E);
    N := ClosureGroup(Group(Concatenation(List([1..3],i->GeneratorsOfGroup(Image(Embedding(P,i),E))))),Product([1..3],i->Image(Embedding(P,i),t)));
    Check2(Index(P,N)=4 and DerivedSubgroup(N)=DerivedSubgroup(P));
  od;
  Print("Cube H=",IdGroup(H)," checked ",Length(MaximalSubgroups(H))," markings\n");
end;;

AuditNear2 := function(H,U,homs,hid,idx)
  local S,P,c,M,N,ns,ms,ids,cl,profile;
  S := Image(IsomorphismPcGroup(SemidirectProduct(H,homs[idx+1],U)));
  P := SylowSubgroup(S,2); c := First(SylowSubgroup(S,3),x->Order(x)=3);
  if Size(DerivedSubgroup(P))<16 then return []; fi;
  ms := QuotientKernels2(P,CyclicGroup(4));
  if IsEmpty(ms) then return []; fi;
  ns := Filtered(QuotientKernels2(P,ElementaryAbelianGroup(4)),N->
    N^c=N and ForAny(GeneratorsOfGroup(P),x->not (x^c/x) in N)
    and not IsAbelian(N) and DerivedSubgroup(N)<>DerivedSubgroup(P));
  profile := G->Collected(List(ConjugacyClasses(G),C->[Size(C),Order(Representative(C))]));
  ids := []; cl := NilpotencyClassOfGroup(P);
  for N in ns do
    for M in ms do
      if ClosureGroup(M,N)<>P or AbelianInvariants(M)<>AbelianInvariants(N) then continue; fi;
      Check2(Size(Centre(M))=Size(Centre(N)) and DerivedSubgroup(M)<>DerivedSubgroup(N));
      if cl=2 then
        Check2(Size(DerivedSubgroup(P))=16 and profile(M)<>profile(N));
        Check2(ForAll([M,N],G->NilpotencyClassOfGroup(G)=2 and Exponent(G)=4 and AbelianInvariants(DerivedSubgroup(G))=[2,2]));
      else
        Check2(cl=3 and RankPGroup(P)=4 and AbelianInvariants(Centre(P))=[2,2,2,2]);
        Check2(IsAbelian(DerivedSubgroup(P)) and AbelianInvariants(DerivedSubgroup(P))=[2,2,2,4]);
        Check2(List([M,N],NilpotencyClassOfGroup)=[2,3] and List([M,N],Exponent)=[4,8]);
        Check2(List([M,N],G->AbelianInvariants(DerivedSubgroup(G)))=[[2,2,2],[2,4]]);
        Check2(Size(Intersection(DerivedSubgroup(M),DerivedSubgroup(N)))=2);
        Check2(ForAll([M,N],G->AbelianInvariants(Centre(G))=[2,2,2,2]));
      fi;
      Add(ids,[IdGroup(M)[2],IdGroup(N)[2]]);
    od;
  od;
  if not IsEmpty(ids) then Print("H=96_",hid," index=",idx," class=",cl," ID histogram ",Collected(ids),"\n"); fi;
  return ids;
end;;

AuditRow2 := function(hid)
  local U,H,homs,ids,idx;
  U := SmallGroup(32,2); H := SmallGroup(96,hid);
  homs := AllHomomorphismClasses(H,AutomorphismGroup(U));
  ids := [];
  for idx in [0..Length(homs)-1] do
    Append(ids,AuditNear2(H,U,homs,hid,idx));
  od;
  Print("H=96_",hid," homs=",Length(homs)," near=",Length(ids),"\n");
  Check2(Number(ids,id->id[2]=10515)=([4,7])[hid-69] and Length(ids)=([36,39])[hid-69]);
end;;

if not IsBound(chunk) then chunk := 1; fi;
if chunk=1 then
  for u in [TrivialGroup(),CyclicGroup(2),CyclicGroup(4),CyclicGroup(8),CyclicGroup(16)] do SmallControls2(u); od;
  for u in [ElementaryAbelianGroup(4),QuaternionGroup(IsPcGroup,8),DihedralGroup(IsPcGroup,8)] do CubeControls2(u); od;
elif chunk=2 then
  for u in [CyclicGroup(4),AbelianGroup([4,2]),SmallGroup(16,4)] do WreathControls2(u); od;
elif chunk=3 then
  AuditRow2(70); AuditRow2(71);
fi;
Print("PASS chunk ",chunk,"\n");
QUIT;
