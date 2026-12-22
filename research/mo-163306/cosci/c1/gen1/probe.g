SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
Tr := function(G,H)
  local reps,B,inds,p,gs,fn,ig;
  reps:=List(RightCosets(G,H),Representative);
  p:=NaturalHomomorphismByNormalSubgroup(H,DerivedSubgroup(H));
  gs:=GeneratorsOfGroup(G);
  fn:=function(x)
    return Product(reps,r->Image(p,r*x/First(reps,s->r*x/s in H)));
  end;
  ig:=Group(List(gs,fn));
  return [AbelianInvariants(H),AbelianInvariants(ig),AbelianInvariants(Image(p)/ig)];
end;;
FS:=function(G)
  local tbl,chi,co,inds;
  tbl:=CharacterTable(G); chi:=Irr(tbl);
  inds:=List([1..Log2Int(Exponent(G))],k->Indicator(tbl,chi,2^k));
  return Collected(List([1..Length(chi)],i->[chi[i][1],Conductor(ValuesOfClassFunction(chi[i])),List(inds,v->v[i])]));
end;;
GG:=function(G)
  local hs,ks,cls;
  hs:=MaximalSubgroups(G); ks:=EvKernelsToC4(G);
  cls:=ConjugacyClasses(G);
  return [AbelianInvariants(G),CharacterDegrees(G),FS(G),Collected(List(hs,h->Tr(G,h))),
     Collected(List(ks,h->Tr(G,h))),Collected(List(cls,c->[Size(c),Order(Representative(c))])),
     Collected(List(cls,c->[Size(c),Order(Representative(c)),AbelianInvariants(Centralizer(G,Representative(c)))]))];
end;;
Probe:=function(P,N)
  local G,V;
  G:=Filtered(MaximalSubgroups(P),g->IsSubgroup(g,N));
  V:=List(G,GG);
  Print("metrics ",List([1..Length(V[1])],i->Length(Set(V,v->v[i]))),"\n");
end;;
GenOneTest:=function(P)
  local A,M,n,t,tt;
  A:=EvKernelsToC4(P); tt:=EvTriples(P);
  for t in tt[2] do
    n:=t[1];
    if Length(Set(tt[1]{t[2]},AbelianInvariants))=1 and ForAny(A,m->Size(ClosureGroup(m,n))=Size(P) and EvInv(m)=EvInv(n) and EvIso(m,n)) then
      Probe(P,n); return;
    fi;
  od;
  Print("no equal ab\n");
end;;
if not IsBound(OnlyFunctions) then
  Print("SG(128,696) "); GenOneTest(SmallGroup(128,696));
  Read("aletheia/r1_yes/cand_equal_involutions_counterexample.g");
  pair:=EqualInvolutionsData();; Print("order-2048 equal involutions "); Probe(pair[1],pair[3]);
  Read("evolve/cands/g9_A1.g");
  pp:=Candidate();; Print("g9_A1 "); Probe(pp,Subgroup(pp,Pcgs(pp){[3..10]}));
  if not IsBound(namesGen1) then namesGen1:=["g9_B1","g8_A0"]; fi;
  for nnn in namesGen1 do
    Print(nnn," "); Read(Concatenation("evolve/cands/",nnn,".g")); GenOneTest(Candidate());
  od;
  Print("DONE\n");
fi;
