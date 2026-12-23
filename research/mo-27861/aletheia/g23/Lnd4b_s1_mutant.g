Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

Require := function(ok,reason)
  if not ok then ScreenFail(reason); fi;
end;;

Hypercenter := function(G)
  local Z,Zn,epi;
  Z := TrivialSubgroup(G);
  while true do
    epi := NaturalHomomorphismByNormalSubgroup(G,Z);
    Zn := PreImage(epi,Center(Image(epi)));
    if Zn = Z then return Z; fi;
    Z := Zn;
  od;
end;;

Successor := function(P,pi,Q)
  local A,DP,eQ,eA,chosen,q,a,Pplus,rho;
  A := AutomorphismGroup(P);
  DP := DirectProduct(Q,A);
  eQ := Embedding(DP,1);
  eA := Embedding(DP,2);
  chosen := [];
  for q in Elements(Q) do
    for a in Elements(A) do
      if ForAll(GeneratorsOfGroup(P),
          x -> Image(pi,Image(a,x)) = Image(pi,x)^q) then
        Add(chosen,Image(eQ,q)*Image(eA,a));
      fi;
    od;
  od;
  Require(not IsEmpty(chosen),"empty successor");
  Pplus := Group(chosen);
  rho := GroupHomomorphismByImages(Pplus,Q,
    GeneratorsOfGroup(Pplus),
    List(GeneratorsOfGroup(Pplus),x -> Image(Projection(DP,1),x)));
  Require(Image(rho)=Q,"successor projection is not onto");
  return rec(P:=P,pi:=pi,Q:=Q,A:=A,DP:=DP,eQ:=eQ,eA:=eA,
    Pplus:=Pplus,rho:=rho);
end;;

CoverData := function(P,pi,Q)
  local s,N,H,D,M,C,Pplus,Nplus,Hplus,delta,W,DN,DNH,expected,actual;
  s := Successor(P,pi,Q);
  N := KernelOfMultiplicativeGeneralMapping(pi);
  H := Intersection(N,Hypercenter(P));
  D := FactorGroup(P,H);
  M := FactorGroup(N,H);
  C := Intersection(N,Center(P));
  Pplus := s.Pplus;
  Nplus := KernelOfMultiplicativeGeneralMapping(s.rho);
  Hplus := Intersection(Nplus,Hypercenter(Pplus));
  delta := GroupHomomorphismByImages(P,Pplus,
    GeneratorsOfGroup(P),
    List(GeneratorsOfGroup(P),x ->
      Image(s.eQ,Image(pi,x))*Image(s.eA,ConjugatorAutomorphism(P,x))));
  W := Group(Filtered(Elements(H),x -> Image(delta,x) in Hplus));
  DN := Image(delta,N);
  DNH := Group(Concatenation(Elements(DN),Elements(Hplus)));
  Require(IsSubgroup(H,W),"Delta inverse is not in H");
  actual := Size(FactorGroup(Nplus,Hplus));
  expected := Size(M)*Index(H,W)*Index(Nplus,DNH)+1;
  return rec(s:=s,N:=N,H:=H,D:=D,M:=M,C:=C,W:=W,
    Nplus:=Nplus,Hplus:=Hplus,delta:=delta,DN:=DN,DNH:=DNH,
    actual:=actual,expected:=expected);
end;;

MappingsAgree := function(a,b,G)
  return ForAll(GeneratorsOfGroup(G),x -> Image(a,x)=Image(b,x));
end;;

OverQIso := function(P1,pi1,P2,pi2)
  local iso,A,a;
  iso := IsomorphismGroups(P1,P2);
  if iso=fail then return false; fi;
  A := AutomorphismGroup(P2);
  for a in Elements(A) do
    if ForAll(GeneratorsOfGroup(P1),
        x -> Image(pi1,x)=Image(pi2,Image(a,Image(iso,x)))) then
      return true;
    fi;
  od;
  return false;
end;;

AbelianFpDimension := function(G,p)
  return Number(AbelianInvariants(G),n -> n mod p=0);
end;;

AutomorphismsOverQ := function(D,rho)
  local A;
  A := AutomorphismGroup(D);
  return Filtered(Elements(A),a ->
    ForAll(GeneratorsOfGroup(D),x -> Image(rho,Image(a,x))=Image(rho,x)));
end;;

HOneVanishes := function(Q,M,rho)
  local qlist,mlist,lifts,cocycles,val,vals,a,b,z,cob;
  qlist := Elements(Q);
  mlist := Elements(Center(M));
  lifts := List(qlist,q -> PreImagesRepresentative(rho,q));
  val := function(v,q) return v[Position(qlist,q)]; end;
  cocycles := [];
  for vals in Tuples(mlist,Size(qlist)) do
    if val(vals,One(Q))<>One(Center(M)) then continue; fi;
    if ForAll([1..Size(qlist)],i ->
       ForAll([1..Size(qlist)],j ->
         val(vals,qlist[i]*qlist[j]) =
           val(vals,qlist[i])^lifts[j]*val(vals,qlist[j]))) then
      Add(cocycles,vals);
    fi;
  od;
  cob := [];
  for z in Elements(Center(M)) do
    vals := List(lifts,x -> z^x*z^-1);
    AddSet(cob,vals);
  od;
  return ForAll(cocycles,v -> v in cob);
end;;

CheckFormula := function(label,P,pi,Q)
  local d;
  d := CoverData(P,pi,Q);
  Require(d.actual=d.expected,Concatenation(label,": successor kernel formula"));
  Require(Size(d.D)*Size(d.H)=Size(P),Concatenation(label,": D-H orders"));
  Require(Size(d.N)=Size(d.M)*Size(d.H),Concatenation(label,": M-H orders"));
  Require(Size(AutSucc(P))=Size(d.s.A),Concatenation(label,": AutSucc control"));
  return d;
end;;

Q8 := SmallGroup(8,4);
z8 := DerivedSubgroup(Q8);
pi8 := NaturalHomomorphismByNormalSubgroup(Q8,z8);
d8 := CheckFormula("Q8",Q8,pi8,Image(pi8));
Require(Size(d8.H)=2 and Size(d8.Hplus)=4,"Q8: hypercenters do not bite");

S3 := SmallGroup(6,1);
pi3 := NaturalHomomorphismByNormalSubgroup(S3,DerivedSubgroup(S3));
d3 := CheckFormula("S3",S3,pi3,Image(pi3));
Require(Size(d3.H)=1 and Size(d3.Nplus)=6,"S3: nonnilpotent kernel check");

A4 := SmallGroup(12,3);
N4 := DerivedSubgroup(A4);
pi4 := NaturalHomomorphismByNormalSubgroup(A4,N4);
dA4 := CheckFormula("A4",A4,pi4,Image(pi4));
Require(Size(dA4.H)=1 and Size(dA4.M)=4,"A4: centerless kernel check");

FixedS3 := SmallGroup(6,1);
Q2 := CyclicGroup(2);
Pfix := DirectProduct(FixedS3,Q2);
eFix1 := Embedding(Pfix,1);
eFix2 := Embedding(Pfix,2);
rhoFix := Projection(Pfix,2);
dfix := CheckFormula("fixed e2 cover",Pfix,rhoFix,Q2);
Require(Size(Pfix)=12 and Size(dfix.H)=1,"fixed cover: wrong hypercenter");
Require(OverQIso(Pfix,rhoFix,dfix.s.Pplus,dfix.s.rho),
  "fixed cover: successor does not return");
Require(IsomorphismGroups(dfix.D,Pfix)<>fail,"fixed cover: D is not P");
Require(AbelianFpDimension(dfix.D,2)=2,"fixed cover: expected e=2");
Require(AbelianFpDimension(Q2,2)=1,"fixed cover: quotient e must be one");
Require(Size(dfix.M)=6 and Size(Intersection(dfix.M,Center(dfix.D)))=1,
  "fixed cover: M-center conclusion");

Mfixed := KernelOfMultiplicativeGeneralMapping(rhoFix);
innerFixed := List(Elements(Mfixed),m -> ConjugatorAutomorphism(Pfix,m));
aqFixed := AutomorphismsOverQ(Pfix,rhoFix);
Require(Length(aqFixed)=Length(innerFixed),
  "fixed cover: Aut_Q cardinality");
Require(ForAll(aqFixed,a -> ForAny(innerFixed,b -> MappingsAgree(a,b,Pfix)))
    and ForAll(innerFixed,b -> ForAny(aqFixed,a -> MappingsAgree(a,b,Pfix))),
  "fixed cover: Aut_Q is not inner by M");
Require(Size(Center(dfix.Nplus))=1,"fixed cover: successor center changed");

Plevel := Pfix;
rholevel := rhoFix;
for level in [1..2] do
  datalevel := CoverData(Plevel,rholevel,Q2);
  Require(datalevel.actual=datalevel.expected,
    Concatenation("fixed cover level ",String(level),": formula"));
  Require(Size(datalevel.H)=1 and Size(datalevel.Hplus)=1,
    Concatenation("fixed cover level ",String(level),": H not trivial"));
  Require(IsNilpotent(datalevel.H),
    Concatenation("fixed cover level ",String(level),": H not nilpotent"));
  Require(OverQIso(Pfix,rhoFix,datalevel.s.Pplus,datalevel.s.rho),
    Concatenation("fixed cover level ",String(level),": period lost"));
  Require(AbelianFpDimension(Pfix,2)=2 and Size(datalevel.H)=1,
    Concatenation("fixed cover level ",String(level),": e=2 prediction"));
  Plevel := datalevel.s.Pplus;
  rholevel := datalevel.s.rho;
od;

Hfixed := Intersection(Mfixed,Hypercenter(Pfix));
Cfixed := Intersection(Mfixed,Center(Pfix));
Require(Size(Cfixed)=Size(Center(Hfixed)),
  "fixed cover: C is not center of H");
Require(Size(Center(Mfixed))=Size(Center(Mfixed))*Size(Center(Hfixed)),
  "fixed cover: center product order");
Require(ForAll(Elements(Center(Mfixed)),
    z -> ForAll(Elements(Q2),q ->
      z^PreImagesRepresentative(rhoFix,q)=z)),
  "fixed cover: invariant center is nontrivial");
Require(HOneVanishes(Q2,Mfixed,rhoFix),
  "fixed cover: H^1 is nonzero");

P4 := SymmetricGroup(4);
rhoP4 := NaturalHomomorphismByNormalSubgroup(P4,DerivedSubgroup(P4));
dP4 := CheckFormula("S4 e1",P4,rhoP4,Image(rhoP4));
Require(AbelianFpDimension(P4,2)=1 and Size(dP4.H)=1,
  "S4: expected e=1 at 2");
Require(Size(dP4.s.Pplus)=2*Size(P4),
  "S4: missing first factor exposes nonperiodicity");
Require(IsomorphismGroups(P4,AutSucc(P4))<>fail,
  "S4: completeness control");

ScreenPass();
