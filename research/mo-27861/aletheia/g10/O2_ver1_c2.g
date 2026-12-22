# O2 verifier check C2: lemma intermediate claims on class-two groups.
# (i) exp P' = exp P/Z; (ii) for P without abelian direct factor, |ker(Aut P -> Aut P/Z)| = |Hom(P/P', Z)|;
# (iii) |Aut P| >= |P| p^{?}: record min |Aut|/|P| per order.
SizeScreen([200,30]);;
Print("GAP ", GAPInfo.Version, "\n");
HomSize := function(W, Z)
  local r, i, j;
  r := 1;
  for i in AbelianInvariants(W) do for j in AbelianInvariants(Z) do r := r * Gcd(i,j); od; od;
  return r;
end;;
HasAbFactor := function(g)
  local df;
  df := DirectFactorsOfGroup(g);
  return Length(df) > 1 and ForAny(df, IsAbelian);
end;;
for n in [32,64,128,81,243,729,625,3125] do
  cnt := 0; bad := []; t0 := Runtime();
  for i in [1..NrSmallGroups(n)] do
    if Runtime() - t0 > 90000 then break; fi;
    g := SmallGroup(n,i);
    if NilpotencyClassOfGroup(g) <> 2 then continue; fi;
    cenz := Centre(g); derd := DerivedSubgroup(g);
    if Exponent(derd) <> Exponent(g/cenz) then Add(bad, [i,"exp"]); fi;
    if HasAbFactor(g) then continue; fi;
    cnt := cnt + 1;
    A := AutomorphismGroup(g);
    hom := NaturalHomomorphismByNormalSubgroup(g, cenz);
    Q := Image(hom);
    act := function(q, a) return Image(hom, Image(a, PreImagesRepresentative(hom, q))); end;
    img := Action(A, AsList(Q), act);
    T := Size(A) / Size(img);
    if T <> HomSize(g/derd, cenz) then Add(bad, [i, "T", T, HomSize(g/derd, cenz)]); fi;
  od;
  Print("n=", n, " no-ab-factor class2 tested=", cnt, " bad=", bad, "\n");
od;
Print("DONE\n");
QUIT;


