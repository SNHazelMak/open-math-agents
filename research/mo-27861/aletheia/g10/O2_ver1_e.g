# O2 verifier check E: order 256, class>=3 with |Z|=2 (pseudo-random sample, time-capped):
# |Aut| >= |P|; if equal and Aut a 2-group then Z(Aut) is noncyclic.
SizeScreen([200,30]);;
Print("GAP ", GAPInfo.Version, "\n");
n := 256;; N := NrSmallGroups(n);; t0 := Runtime();; tested := 0;; small := [];; eq := [];; bad := [];; seen := 0;;
for k in [1..N] do
  i := ((k*104729) mod N) + 1;
  if Runtime() - t0 > 780000 then break; fi;
  seen := seen + 1;
  g := SmallGroup(n,i);
  if Size(Centre(g)) <> 2 or NilpotencyClassOfGroup(g) < 3 then continue; fi;
  tested := tested + 1;
  A := AutomorphismGroup(g);
  if Size(A) < n then Add(small, i); fi;
  if Size(A) = n then
    Add(eq, i);
    if IsCyclic(Centre(Image(IsomorphismPcGroup(A)))) then Add(bad, i); fi;
  fi;
od;
Print("n=256 visited=", seen, "/", N, " class>=3,|Z|=2 tested=", tested, " |Aut|<|P|: ", small, " equality: ", eq, " cyclic Z(Aut) at equality: ", bad, "\n");
Print("DONE\n");
QUIT;
