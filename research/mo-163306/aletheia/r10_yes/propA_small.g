SizeScreen([4000,24]);; LoadPackage("smallgrp");;
# Proposition A over all groups of order 32, 64, 128 with d(P)=3: D = M cap N = M cap Phi(P) has index 2 in Phi(P)
# whenever MN = P; and K -> M cap Phi is injective on K's (distinct K give distinct D).
bad := 0;; ngr := 0;; npairs := 0;; multiK := 0;;
for n in [32,64,128] do for i in [1..NrSmallGroups(n)] do
  P := SmallGroup(n,i); if RankPGroup(P) <> 3 then continue; fi;
  Ph := FrattiniSubgroup(P);
  nq := Filtered(NormalSubgroups(P), X -> Index(P,X) = 4 and IsSubset(X, DerivedSubgroup(P)));
  C4k := Filtered(nq, X -> IsCyclic(P/X)); V4k := Filtered(nq, X -> not IsCyclic(P/X));
  if C4k = [] then continue; fi; ngr := ngr + 1;
  byK := List(C4k, M -> [ClosureGroup(M,Ph), Intersection(M,Ph)]);
  if Length(Set(List(byK, x->x[1]))) > 1 then multiK := multiK + 1; fi;
  for x in byK do for y in byK do if (x[1]=y[1]) <> (x[2]=y[2]) then bad := bad+1; fi; od;
    if Index(Ph, x[2]) <> 2 then bad := bad + 1; fi; od;
  for M in C4k do for N in V4k do if Size(ClosureGroup(M,N)) = n then npairs := npairs+1;
    if Intersection(M,N) <> Intersection(M,Ph) then bad := bad+1; fi; fi; od; od;
od; od;
Print("groups=", ngr, " with>1 K: ", multiK, " Case2 pairs=", npairs, " violations=", bad, "\n");
QUIT;
