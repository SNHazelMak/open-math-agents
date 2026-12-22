SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
CheckBases := function()
  local d,v,z,f,p,m,n,a,t;
  d := DirectProduct(QuaternionGroup(8),ElementaryAbelianGroup(8));
  Print("Additional base Q8 x C2^3: ",IdGroup(d)," |Aut|=",Size(AutomorphismGroup(d)),"\n");
  d := CyclicGroup(4); z := CyclicGroup(4); v := ElementaryAbelianGroup(4);
  a := GroupHomomorphismByImages(d,d,GeneratorsOfGroup(d),List(GeneratorsOfGroup(d),Inverse));
  f := GroupHomomorphismByImages(z,Group(a),MinimalGeneratingSet(z),[a]);
  t := SemidirectProduct(z,f,d);
  p := DirectProduct(t,v);
  n := Image(Embedding(p,1));
  m := ClosureGroup(Image(Embedding(p,1),Image(Embedding(t,2))),Image(Embedding(p,2)));
  Print("Trivial A4, z inverts D=C4: |P|=",Size(p)," derived orders M,N,P=",List([m,n,p],g->Size(DerivedSubgroup(g))),"\n");
end;;
CheckBases();
CheckProduct := function(p)
  local m,n,k,count,central,hs,all,h,f,gs;
  count := 0; central := 0; hs := [0,0,0]; all := 0;
  for k in GQuotients(p,ElementaryAbelianGroup(4)) do
    n := Kernel(k);
    gs := List(MinimalGeneratingSet(Image(k)),x->PreImage(k,Group(x)));
    Add(gs,PreImage(k,Group(Product(MinimalGeneratingSet(Image(k))))));
    for f in GQuotients(p,CyclicGroup(4)) do
      m := Kernel(f);
      if Size(Image(k,m))<>4 or IdGroup(m)<>IdGroup(n) then continue; fi;
      count := count+1;
      if not IsSubset(n,Centralizer(p,n)) then central := central+1; fi;
      h := Length(Set(List(gs,g->IdGroup(Intersection(m,g)))));
      hs[h] := hs[h]+1;
      if Length(Set(List(gs,IdGroup)))=1 then all := all+1; fi;
    od;
  od;
  Print("P=",IdGroup(p)," [Case 2 iso, external centralizer, H types 1/2/3, G types 1] ",[count,central,hs,all],"\n");
end;;
CheckProduct(DirectProduct(SmallGroup(128,696),CyclicGroup(2)));
QUIT;
