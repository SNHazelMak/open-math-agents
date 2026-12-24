SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# Check identity used in Lemma U: s involution, c=[s,v] central in <s,v> => (v*s)^2 = v^2*[s,v]
# and the parity fact: in Case-2 markings (P/M~C4, P/N~C2^2, MN=P), g in N even (g in K) => g^2 in D; g odd => g^2 notin M.
bad:=0;; tests:=0;; cases:=0;;
for n in [32,64] do for i in [1..NrSmallGroups(n)] do
  G:=SmallGroup(n,i);
  for s in Filtered(Elements(G),x->Order(x)=2) do
    for v in Elements(G) do
      c:=Comm(s,v);
      if ForAll([s,v],y->y*c=c*y) then tests:=tests+1;
        if (v*s)^2<>v^2*c then bad:=bad+1; fi; fi;
    od; od;
  if n=32 then
   ns:=NormalSubgroups(G);
   for M in Filtered(ns,X->Index(G,X)=4 and IsCyclic(G/X)) do
    for N in Filtered(ns,X->Index(G,X)=4 and not IsCyclic(G/X)) do
     if Size(ClosureGroup(M,N))<>Size(G) then continue; fi;
     cases:=cases+1; D:=Intersection(M,N);
     K:=ClosureGroup(M,FrattiniSubgroup(G));
     for g in Elements(N) do
       if g in K and not g^2 in D then bad:=bad+1; fi;
       if not g in K and g^2 in M then bad:=bad+1; fi;
     od; od; od;
  fi;
od; od;
Print("identity tests ",tests," case2 markings ",cases," failures ",bad,"\n");
