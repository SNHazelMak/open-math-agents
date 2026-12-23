SizeScreen([4000,24]);
# One-relation power edits of the stem collector. Consistency and MaxAb only.
Build := function(pow2)
  local F, a, c, tr, i, P;
  F := FreeGroup(12);
  a := GeneratorsOfGroup(F);
  c := SingleCollector(a, 2);
  SetPower(c, 1, a[6]);
  SetPower(c, 2, pow2(a));
  SetPower(c, 3, a[9]);
  for i in [4, 6, 9] do SetPower(c, i, a[12]); od;
  for tr in [[2,1,7],[3,1,6],[3,2,7],[4,3,8],[5,1,11],[5,3,10],
             [6,2,10],[7,1,10],[8,3,11],[9,4,11],[4,1,12],[6,3,12]] do
    SetConjugate(c, tr[1], tr[2], a[tr[1]] * a[tr[3]]);
  od;
  P := GroupByRws(c);
  return P;
end;
MaxAb := function(X)
  return Collected(List(MaximalSubgroups(X), H -> AbelianInvariants(H)));
end;
Try := function(name, pow2)
  local P, a, M, N, G, ok;
  P := Build(pow2);
  Print(name, " |P| ", Size(P), "\n");
  if Size(P) <> 4096 then return; fi;
  a := Pcgs(P);
  M := Subgroup(P, a{[1,2,4,5,6,7,8,10,11,12]});
  N := Subgroup(P, a{[3..12]});
  if Index(P, M) <> 4 or Index(P, N) <> 4 then
    Print(name, " bad indices\n"); return;
  fi;
  G := List([a[1], a[2], a[1]*a[2]], v -> ClosureGroup(N, v));
  Print(name, " Mab=Nab ", MaxAb(M) = MaxAb(N), "\n");
  Print(name, " G1 ", MaxAb(G[1]), "\n");
  Print(name, " G2 ", MaxAb(G[2]), "\n");
  Print(name, " G3 ", MaxAb(G[3]), "\n");
  ok := MaxAb(G[1]) = MaxAb(G[2]) and MaxAb(G[2]) = MaxAb(G[3]);
  Print(name, " Gequal ", ok, "\n");
end;
Try("y2=r", a -> a[12]);
Try("y2=w", a -> a[6]);
Try("y2=h", a -> a[7]);
QUIT;
