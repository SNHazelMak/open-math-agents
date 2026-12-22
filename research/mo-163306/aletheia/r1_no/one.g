SizeScreen([4000,24]);; LoadPackage("smallgrp");;
Prof := H -> Collected(List(AsList(H), Order));;
P := SmallGroup(128,1614);; Fr := FrattiniSubgroup(P);;
Print("rank ", Size(P/Fr), " class ", NilpotencyClassOfGroup(P), " ab ", AbelianInvariants(P), "\n");
Ms := List(GQuotients(P, CyclicGroup(4)), Kernel);; Ns := List(GQuotients(P, ElementaryAbelianGroup(4)), Kernel);;
done := false;;
for N in Ns do for M in Ms do
  if done or Prof(M) <> Prof(N) or IsSubgroup(ClosureGroup(M,Fr), N) then continue; fi;
  hN := NaturalHomomorphismByNormalSubgroup(P, N);; Gs := List(MaximalSubgroups(Image(hN)), S -> PreImage(hN, S));;
  if Length(Set(List(Gs, Prof))) = 1 then
    Print("M=", IdGroup(M), " N=", IdGroup(N), " Gs=", List(Gs, IdGroup), " Gab=", List(Gs, AbelianInvariants), " Mab=", AbelianInvariants(M), " Nab=", AbelianInvariants(N), "\n");
    done := true;
  fi;
od; od;
QUIT;

