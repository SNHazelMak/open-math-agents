# Parent g7_B1 (index-2 subgroup of C8 wr C2^2) re-presented on a central-series pcgs;
# one conjugation relation mutated: g5^g1 multiplied by the central generator g13.
Candidate := function()
  local T, W, F, q, Q, maxs, K, P0, pc, n, pw, cj, Fr, f, rws, i, j, w;
  T := Group((1,2)(3,4), (1,3)(2,4));
  W := WreathProduct(CyclicGroup(IsPermGroup, 8), T);
  F := FrattiniSubgroup(W);
  q := NaturalHomomorphismByNormalSubgroup(W, F);
  Q := Image(q);
  maxs := Filtered(MaximalSubgroupClassReps(Q), H -> Index(Q, H) = 2);
  K := Image(IsomorphismPcGroup(PreImage(q, maxs[1])));
  P0 := PcGroupWithPcgs(PcgsCentralSeries(K));
  P0 := Image(IsomorphismRefinedPcGroup(P0));
  pc := Pcgs(P0); n := Length(pc);
  pw := List([1..n], i -> ExponentsOfPcElement(pc, pc[i]^2));
  cj := List([1..n], j -> List([1..j-1], i -> ExponentsOfPcElement(pc, pc[j]^pc[i])));
  cj[5][1][13] := (cj[5][1][13] + 1) mod 2;
  Fr := FreeGroup(n); f := GeneratorsOfGroup(Fr);
  rws := SingleCollector(Fr, List([1..n], i -> 2));
  w := e -> Product([1..n], k -> f[k]^e[k]);
  for i in [1..n] do SetPower(rws, i, w(pw[i])); od;
  for j in [2..n] do for i in [1..j-1] do
    if w(cj[j][i]) <> f[j] then SetConjugate(rws, j, i, w(cj[j][i])); fi;
  od; od;
  UpdatePolycyclicCollector(rws);
  return GroupByRwsNC(rws);
end;
