# Try extra relators that cut |P| to <= 16384 without killing the z's.
SizeScreen([4000, 24]);
names := ["t", "x", "y", "a", "b"];
Build := function(tag, extra)
  local F, t, x, y, a, b, z1, z2, z3, z4, basic, r, z, g, G, hom, P, imgs, i, j, k, key, Target;
  F := FreeGroup("t","x","y","a","b","z1","z2","z3","z4");
  t:=F.1; x:=F.2; y:=F.3; a:=F.4; b:=F.5;
  z1:=F.6; z2:=F.7; z3:=F.8; z4:=F.9;
  basic := [t, x, y, a, b];
  r := [t^4, x^4, y^2, a^4, b^2, z1^2, z2^2, z3^2, z4^2,
        x^2 / Comm(a, t),
        Comm(t, x), Comm(t, y), Comm(x, y), Comm(x, b), Comm(y, b)];
  Append(r, extra(F));
  for z in [z1, z2, z3, z4] do
    for g in GeneratorsOfGroup(F) do Add(r, Comm(z, g)); od;
  od;
  for i in [1..5] do
    for j in [1..5] do
      for k in [1..5] do
        key := Concatenation(names[i], names[j], names[k]);
        if key in ["abx", "bax", "axb", "xab"] then Add(r, Comm(Comm(basic[i], basic[j]), basic[k]) / z1);
        elif key in ["aby", "bay", "ayb", "yab"] then Add(r, Comm(Comm(basic[i], basic[j]), basic[k]) / z2);
        elif key in ["axa", "xaa"] then Add(r, Comm(Comm(basic[i], basic[j]), basic[k]) / z3);
        elif key in ["btb", "tbb"] then Add(r, Comm(Comm(basic[i], basic[j]), basic[k]) / z4);
        else Add(r, Comm(Comm(basic[i], basic[j]), basic[k])); fi;
      od;
    od;
  od;
  G := F / r;
  hom := EpimorphismPGroup(G, 2, 4);
  P := Image(hom);
  imgs := List(GeneratorsOfGroup(G), gg -> Image(hom, gg));
  Print(tag, " |P|=", Size(P), " class=", NilpotencyClassOfGroup(P),
        " d=", RankPGroup(P), " ab=", AbelianInvariants(P),
        " z ", List(imgs{[6..9]}, Order), "\n");
  if Size(P) <= 16384 and Size(P) >= 8192 and NilpotencyClassOfGroup(P) >= 3 then
    PrintTo(Concatenation("cand_", tag, ".g"),
            "Candidate:=function() return PcGroupCode(", CodePcGroup(P), ",", Size(P), "); end;;\n");
    Print("WROTE cand_", tag, ".g\n");
  fi;
end;
Build("A", F -> [Comm(F.3, F.4) / Comm(F.4, F.5)]);          # [y,a]=[a,b]
Build("B", F -> [F.4^2 / F.1^2]);                            # a^2=t^2
Build("C", F -> [Comm(F.2, F.4) / Comm(F.4, F.5)]);          # [x,a]=[a,b]
Build("D", F -> [Comm(F.3, F.4) / Comm(F.4, F.5), F.4^2 / F.1^2]);
Build("E", F -> [Comm(F.1, F.5)^2 / F.9]);                   # [t,b]^2 = z4
Build("F", F -> [F.2^2 / F.1^2]);                            # x^2=t^2
QUIT;
