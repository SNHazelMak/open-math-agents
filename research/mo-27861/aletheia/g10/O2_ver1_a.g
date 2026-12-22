# O2 verifier check A: class-two lemma on further orders; identify every equality case with D8 / M_a.
SizeScreen([200,30]);;
Print("GAP ", GAPInfo.Version, "\n");
ModGroup := function(a)
  local f, x, y, g;
  f := FreeGroup("x","y"); x := f.1; y := f.2;
  g := f/[x^(2^(a+1)), y^2, y^-1*x*y*x^-(1+2^a)];
  return Image(IsomorphismPcGroup(g));
end;;
ModIds := List([1..6], a -> IdGroup(ModGroup(a)));;   # a=1 gives D8
Print("modular ids: ", ModIds, "\n");
Check := function(n, tmax)
  local p, i, g, a, tested, eq, t0, lst, small, bad;
  p := FactorsInt(n)[1]; tested := 0; eq := []; small := []; bad := [];
  t0 := Runtime();
  for i in [1..NrSmallGroups(n)] do
    if Runtime() - t0 > tmax then Print("  (time cap reached at i=", i, ")\n"); break; fi;
    g := SmallGroup(n,i);
    if NilpotencyClassOfGroup(g) <> 2 then continue; fi;
    tested := tested + 1;
    a := Size(AutomorphismGroup(g));
    if a < n then Add(small, i); fi;
    if a = n then
      Add(eq, i);
      if not [n,i] in ModIds then Add(bad, i); fi;
    fi;
  od;
  Print("n=", n, " class2 tested=", tested, " |Aut|<|P|: ", small, " equality: ", eq,
        " non-modular equalities: ", bad, "\n");
end;;
for n in [8,16,32,64,128,27,81,243,729,125,625,3125,49,343,2401,16807,121,1331,14641,161051,15625] do
  Check(n, 150000);
od;
Print("DONE\n");
QUIT;



