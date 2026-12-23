# Equalize exponents: either cancel (tb)^2 against t^2, or let x have order 8.
SizeScreen([4000, 24]);
names := ["t", "x", "y", "a", "b"];
Build := function(tag, powers, extra)
  local F, t, x, y, a, b, z1, z2, z3, z4, basic, r, z, g, G, hom, P, imgs, i, j, k, key, D, N, M;
  F := FreeGroup("t","x","y","a","b","z1","z2","z3","z4");
  t:=F.1; x:=F.2; y:=F.3; a:=F.4; b:=F.5;
  z1:=F.6; z2:=F.7; z3:=F.8; z4:=F.9;
  basic := [t, x, y, a, b];
  r := powers(F);
  Append(r, [z1^2, z2^2, z3^2, z4^2, x^2 / Comm(a, t),
             Comm(t, x), Comm(t, y), Comm(x, y), Comm(x, b), Comm(y, b),
             Comm(y, a) / Comm(a, b)]);
  Append(r, extra(F));
  for z in [z1, z2, z3, z4] do
    for g in GeneratorsOfGroup(F) do Add(r, Comm(z, g)); od;
  od;
  for i in [1..5] do
    for j in [1..5] do
      for k in [1..5] do
        key := Concatenation(names[i], names[j], names[k]);
        if key in ["axa", "xaa"] then Add(r, Comm(Comm(basic[i], basic[j]), basic[k]) / z3);
        elif key in ["btb", "tbb"] then Add(r, Comm(Comm(basic[i], basic[j]), basic[k]) / z4);
        elif key in ["abx", "bax", "axb", "xab", "aby", "bay", "ayb", "yab"] then
          Add(r, Comm(Comm(basic[i], basic[j]), basic[k]));
        else Add(r, Comm(Comm(basic[i], basic[j]), basic[k])); fi;
      od;
    od;
  od;
  G := F / r;
  hom := EpimorphismPGroup(G, 2, 4);
  P := Image(hom);
  imgs := List(GeneratorsOfGroup(G), gg -> Image(hom, gg));
  Print(tag, " |P|=", Size(P), " class=", NilpotencyClassOfGroup(P),
        " exp=", Exponent(P), " d=", RankPGroup(P),
        " z ", List(imgs{[6..9]}, Order),
        " tb ", Order(imgs[1]*imgs[5]), " x ", Order(imgs[2]), "\n");
  if Size(P) >= 8192 and Size(P) <= 16384 and Order(imgs[9]) = 2 then
    D := Subgroup(P, [imgs[4], imgs[5], imgs[1]^2, imgs[2]^2]);
    N := ClosureGroup(D, [imgs[1]]);
    M := ClosureGroup(D, [imgs[2], imgs[3]]);
    Print("  |N| ", Size(N), " expN ", Exponent(N), " |ZN| ", Size(Centre(N)),
          " |M| ", Size(M), " expM ", Exponent(M), " |ZM| ", Size(Centre(M)), "\n");
    if Exponent(N) = Exponent(M) then
      PrintTo(Concatenation("cand_", tag, ".g"),
              "Candidate:=function() return PcGroupCode(", CodePcGroup(P), ",", Size(P), "); end;;\n");
      Print("  WROTE cand_", tag, ".g\n");
    fi;
  fi;
end;
pow := F -> [F.1^4, F.2^4, F.3^2, F.4^4, F.5^2];
Build("t2z4", pow, F -> [F.1^2 / F.9]);
Build("t2comm", pow, F -> [F.1^2 / Comm(F.5, F.1)^2]);
Build("x8", F -> [F.1^4, F.2^8, F.3^2, F.4^4, F.5^2], F -> []);
QUIT;
