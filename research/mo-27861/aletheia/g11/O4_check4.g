# O4_check4.g -- stage 3: compute Z(Aut G) for the stage-2 survivors (O4_stage2.txt,
# rows "n i s roles") of order n not in SKIP, and test the role conditions on
# c = |Z(Aut G)| (see O4_gen.md section 5):
#   K   : Z(G) a p-group; Z(Aut G) = Z(L) a p-group; n c / s a p-power integer (|Out L|).
#   Kpq : |Z(G)| = pq; Z(Aut G) = Z(L) a {p,q}-group with q | c; n c / s a {p,q}-integer.
#   La  : Z(Aut G) = Z(K) cyclic p-group or of order p^2, p | |Z(G)|; n c / s a p-power integer.
#   Lpq : Z(Aut G) = Z(K) cyclic of order pq, p < q, q | |Z(G)|, pi(Z(G)) in {p,q};
#         n c / s a {p,q}-integer.
# Output rows "n i s c survive?" ; survivors would need |Aut(Aut G)| = n checked.
# Usage: set PART, NPARTS, OUTFILE, SKIP, then Read this file.
rows := List(Filtered(SplitString(StringFile("O4_stage2.txt"), "\n"), x -> x <> ""),
             l -> SplitString(l, " "));
rows := Filtered(rows, r -> not Int(r[1]) in SKIP);
PIn := function(m, ps)   # is m a positive integer all of whose primes lie in ps?
  return IsPosInt(m) and IsSubset(ps, Filtered(Set(Factors(m)), x -> x > 1));
end;
PrintTo(OUTFILE, "");
k := 0;; cnt := [0, 0];;
for r in rows do
  k := k + 1;
  if k mod NPARTS <> PART then continue; fi;
  n := Int(r[1]);; i := Int(r[2]);; s := Int(r[3]);;
  G := SmallGroup(n, i);
  ZG := Centre(G);;
  pz := Set(Factors(Size(ZG)));
  ZA := Centre(AutomorphismGroup(G));
  c := Size(ZA);
  pc := Filtered(Set(Factors(c)), x -> x > 1);
  oL := n * c / s;
  ok := false;
  if Length(pz) = 1 then
    p := pz[1];
    # K role (Z(G) cyclic p-power or order p^2 is already guaranteed by stage 2)
    if PIn(c, [p]) and c > 1 and PIn(oL, [p]) then ok := true; fi;
    # La role
    if PIn(c, [p]) and c > 1 and (IsCyclic(ZA) or c = p^2) and PIn(oL, [p]) then ok := true; fi;
  fi;
  if Length(pz) = 2 and Size(ZG) = pz[1] * pz[2] then
    if c > 1 and PIn(c, pz) and c mod pz[2] = 0 and PIn(oL, pz) then ok := true; fi;
  fi;
  if Length(pc) = 2 and c = pc[1] * pc[2] and Size(ZG) mod pc[2] = 0
     and IsSubset(pc, pz) and PIn(oL, pc) then ok := true; fi;
  cnt[1] := cnt[1] + 1;
  if ok then cnt[2] := cnt[2] + 1; fi;
  AppendTo(OUTFILE, n, " ", i, " ", s, " ", c, " ", ok, "\n");
od;
AppendTo(OUTFILE, "# part ", PART, " checked ", cnt[1], " survivors ", cnt[2], " DONE\n");
QUIT;
