SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("cosci/c4/test1/lib.g");;
SocG := X -> Group(Concatenation([One(X)], Filtered(Centre(X), z -> z^2 = One(X))));
Chk := function(P,M,N)
  local D,G,W,R,U,S,p,n,g,m,d,HN,KN,Hs,Ks,K0,J,h,x,res;
  res := [];
  D := Intersection(M,N);
  G := Filtered(NormalSubgroups(P), X -> Index(P,X)=2 and IsSubset(X,N));
  W := SocG(N); R := SocG(P); U := SocG(M); S := SocG(D);
  Add(res, ["hypT1", IsSubset(D,W) and IsSubset(W,R) and Index(W,R)=2 and ForAll(G, X -> Intersection(W,Centre(X))=R)]);
  p := Polar4(P); n := CD4(p,N); g := List(G, X -> CD4(p,X));
  HN := Sub4(p,n.H); KN := Sub4(p,n.K);
  Hs := List(g, x -> Sub4(p,x.H)); Ks := List(g, x -> Sub4(p,x.K));
  Add(res, ["T1", ForAll(g, x -> x.m = n.m) and ForAll(Hs, X -> IsSubset(X,HN)) and ForAll(Ks, X -> IsSubset(KN,X)) and IsSubset(KN,W)]);
  Add(res, ["UleD,[S:U]", IsSubset(D,U), Size(S)/Size(U)]);
  m := CD4(p,M); d := CD4(p,D);
  Add(res, ["m(M),m(D),m(N)", m.m, d.m, n.m]);
  Add(res, ["common", Length(Set(Ks))=1, "UleKN", IsSubset(KN,U), "SleKN", IsSubset(KN,S), "[HN D:D]", Index(ClosureGroup(HN,D),D)]);
  if Length(Set(Ks))=1 then
    K0 := Ks[1]; J := Centralizer(P,K0);
    Add(res, ["JcapG=H", List([1..3], i -> Intersection(J,G[i])=Hs[i]), "CP(U)=MHN", Centralizer(P,U)=ClosureGroup(M,HN)]);
    Add(res, ["UleK0", IsSubset(K0,U), "SnK0leU", IsSubset(U,Intersection(S,K0)), "[S:SnK0]", Size(S)/Size(Intersection(S,K0))]);
  fi;
  Print(res, "\n");
end;;
O9Build := function(i,j)
  local a,c,P;
  a:=GeneratorsOfGroup(FreeGroup(9));
  c:=SingleCollector(a,2);
  SetPower(c,3,a[4]); SetPower(c,4,a[8]);
  SetConjugate(c,5,1,a[5]*a[8]); SetConjugate(c,5,2,a[5]*a[9]);
  for k in [1..3] do
    if [i,j,1][k]=1 then
      SetConjugate(c,6,k,a[6]*a[8]); SetConjugate(c,7,k,a[7]*a[9]);
    fi;
  od;
  P:=GroupByRws(c); a:=Pcgs(P);
  return [P, Subgroup(P,a{[1,2,5,6,7,8,9]}), Subgroup(P,a{[3..9]})];
end;;
for i in [0,1] do for j in [0,1] do x := O9Build(i,j); Chk(x[1],x[2],x[3]); od; od;
QUIT;
