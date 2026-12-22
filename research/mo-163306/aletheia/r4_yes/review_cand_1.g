# Reproduce the moved-kernel counterexample to Conjecture 8 from the completed r4 row.
Candidate := function()
  local H,U,f,S,P,c,X,N,g,M;
  H := SmallGroup(192,191);
  U := SmallGroup(16,2);
  for f in AllHomomorphismClasses(H,AutomorphismGroup(U)) do
    S := Image(IsomorphismPcGroup(SemidirectProduct(H,f,U)));
    P := SylowSubgroup(S,2);
    if Size(DerivedSubgroup(P))<>16 then continue; fi;
    c := First(GeneratorsOfGroup(SylowSubgroup(S,3)),x->Order(x)=3);
    for X in MaximalSubgroupClassReps(P) do
      if X^c=X then continue; fi;
      N := Intersection(X,X^c);
      if N^c<>N or IdGroup(N)<>[256,13325] then continue; fi;
      for g in GQuotients(P,CyclicGroup(4)) do
        M := Kernel(g);
        if M^c<>M and ClosureGroup(M,N)=P and IdGroup(M)=[256,6757] then
          return Image(IsomorphismPcGroup(P));
        fi;
      od;
    od;
  od;
  return fail;
end;
