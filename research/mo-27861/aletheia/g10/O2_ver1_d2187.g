# O2 verifier check D: class-two groups of order 2187, pseudo-random order of the catalogue, time-capped.
SizeScreen([200,30]);;
Print("GAP ", GAPInfo.Version, "\n");
f := FreeGroup("x","y");;
ModIds := List([1..6], a -> IdGroup(Image(IsomorphismPcGroup(f/[f.1^(2^(a+1)), f.2^2, f.2^-1*f.1*f.2*f.1^-(1+2^a)]))));;
n := 2187;; N := NrSmallGroups(n);; t0 := Runtime();; tested := 0;; eq := [];; small := [];; bad := [];; seen := 0;;
for k in [1..N] do
  i := ((k*7919) mod N) + 1;
  if Runtime() - t0 > 780000 then break; fi;
  seen := seen + 1;
  g := SmallGroup(n,i);
  if NilpotencyClassOfGroup(g) <> 2 then continue; fi;
  tested := tested + 1;
  a := Size(AutomorphismGroup(g));
  if a < n then Add(small, i); fi;
  if a = n then Add(eq, i); if not [n,i] in ModIds then Add(bad, i); fi; fi;
  if tested mod 200 = 0 then Print("  progress catalogue-visited=", seen, " class2 tested=", tested, " eq=", eq, " small=", small, " bad=", bad, "\n"); fi;
od;
Print("n=", n, " visited=", seen, "/", N, " class2 tested=", tested, " |Aut|<|P|: ", small, " equality: ", eq, " non-modular: ", bad, "\n");
Print("DONE\n");
QUIT;

