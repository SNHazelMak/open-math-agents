SizeScreen([4000,24]);; LoadPackage("smallgrp");;
# Check Proposition A on cand_s7 (|P|=4096, d(P)=3): for every C4-kernel M and every C2^2-kernel N with MN=P,
# D = M cap N = M cap Phi(P), |Phi:D| = 2, and D depends only on K = M Phi(P) (distinct K -> distinct D).
Read("cand_s7.g");; P := Candidate();; Ph := FrattiniSubgroup(P);;
Print("d(P)=", Length(MinimalGeneratingSet(P)), "\n");
nq := Filtered(NormalSubgroups(P), X -> Index(P,X) in [4]);;
C4k := Filtered(nq, X -> IsCyclic(P/X));; V4k := Filtered(nq, X -> not IsCyclic(P/X));;
Print("#C4-kernels=", Length(C4k), " #V4-kernels=", Length(V4k), "\n");
ok := true;; byK := [];;
for M in C4k do
  K := ClosureGroup(M, Ph); DK := Intersection(M, Ph);
  if Index(Ph, DK) <> 2 then ok := false; fi;
  for N in V4k do if Size(ClosureGroup(M,N)) = Size(P) and Intersection(M,N) <> DK then ok := false; fi; od;
  Add(byK, [K, DK]);
od;
for x in byK do for y in byK do
  if (x[1] = y[1]) <> (x[2] = y[2]) then ok := false; fi; od; od;
Print("#distinct K=", Length(Set(List(byK, x->x[1]))), " #distinct D=", Length(Set(List(byK, x->x[2]))), " PropA_ok=", ok, "\n");
QUIT;
