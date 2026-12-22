# H9 (Jennings singular count lemma), H12 (class-2 exp-4 equal singular counts). Run in mo-163306.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Delta3 := function(P)
  local Dp;
  Dp := DerivedSubgroup(P);
  return ClosureGroup(CommutatorSubgroup(Dp, P), List(GeneratorsOfGroup(Dp), x -> x^2));
end;;
# for cosets x F of F in H: [#reps-convention, #any, #all]
Cnt := function(H, F, d3)
  local reps, any, all, rep, c, sq;
  reps := AsList(RightTransversal(H, F));
  rep := Number(reps, x -> x^2 in d3);
  any := 0; all := 0;
  for c in reps do
    sq := List(AsList(F), f -> (f*c)^2 in d3);
    if ForAny(sq, b -> b) then any := any + 1; fi;
    if ForAll(sq, b -> b) then all := all + 1; fi;
  od;
  return [rep, any, all];
end;;
H9 := function(n)
  local i, P, F, d3, H, l, r, tot, bad, wd, ex;
  tot := 0; bad := [0,0,0]; wd := 0; ex := [];
  for i in [1..NumberSmallGroups(n)] do
    P := SmallGroup(n, i); F := FrattiniSubgroup(P); d3 := Delta3(P);
    for H in MaximalSubgroups(P) do
      tot := tot + 1;
      l := Cnt(H, F, d3);
      r := Cnt(H, FrattiniSubgroup(H), Delta3(H));
      if l[2] <> l[3] then wd := wd + 1; fi;
      if l[1] <> r[1] then bad[1] := bad[1] + 1; if Length(ex) < 3 then Add(ex, [n, i, IdGroup(H), l, r]); fi; fi;
      if l[2] <> r[2] then bad[2] := bad[2] + 1; fi;
      if l[3] <> r[3] then bad[3] := bad[3] + 1; fi;
    od;
  od;
  Print("H9 order ", n, " pairs ", tot, " notWellDefinedLHS ", wd, " mismatches[rep,any,all] ", bad, " ex ", ex, "\n");
end;;
H12 := function(n)
  local i, P, F, d3, tt, tr, Ms, G, cnt, hits, ex, elig;
  hits := 0; elig := 0; ex := [];
  for i in [1..NumberSmallGroups(n)] do
    P := SmallGroup(n, i);
    if IsAbelian(P) or NilpotencyClassOfGroup(P) > 2 or Exponent(P) > 4 then continue; fi;
    d3 := Delta3(P); if Size(d3) > 4 then continue; fi;
    if Length(AbelianInvariants(P)) < 3 or not 4 in AbelianInvariants(P) then continue; fi;
    F := FrattiniSubgroup(P);
    Ms := Filtered(List(GQuotients(P, CyclicGroup(4)), Kernel), x -> true);
    for tr in List(GQuotients(P, ElementaryAbelianGroup(4)), Kernel) do
      if not ForAny(Ms, m -> Size(ClosureGroup(m, tr)) = n) then continue; fi;
      elig := elig + 1;
      G := Filtered(MaximalSubgroups(P), g -> IsSubgroup(g, tr));
      cnt := List(G, g -> Cnt(g, F, d3));
      if Length(Set(cnt)) = 1 then hits := hits + 1; if Length(ex) < 5 then Add(ex, [n, i, cnt[1], ForAny(Ms, m -> Size(ClosureGroup(m, tr)) = n and IdGroup(m) = IdGroup(tr))]); fi; fi;
    od;
  od;
  Print("H12 order ", n, " eligible marks ", elig, " equal singular ", hits, " ex ", ex, "\n");
end;;
for n in [16, 32, 64] do H9(n); od;
for n in [32, 64, 128] do H12(n); od;
QUIT;
