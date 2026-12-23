SizeScreen([4000, 24]);
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/evolve/evaluate.g");;
Cheap := function(G)
  return [AbelianInvariants(G), Size(Centre(G)), Size(DerivedSubgroup(G)),
          AbelianInvariants(DerivedSubgroup(G)), NilpotencyClassOfGroup(G), Exponent(G),
          List(LowerCentralSeries(G), Size)];
end;
Diag := function(path)
  local P, ab, Ms, tt, maxsub, tr, c2, invN, mN, j, best, bj, btr;
  Read(path);
  P := Candidate();
  ab := AbelianInvariants(P);
  Print(path, " |P|=", Size(P), " ab=", ab, "\n");
  Ms := EvKernelsToC4(P);
  tt := EvTriples(P);
  maxsub := tt[1];
  best := -1; bj := 0; btr := fail;
  for tr in tt[2] do
    if IsAbelian(tr[1]) or Size(DerivedSubgroup(tr[1])) < 16 then continue; fi;
    if NilpotencyClassOfGroup(tr[1]) <= 2 then continue; fi;
    if Index(tr[1], DerivedSubgroup(tr[1])) < 32 then continue; fi;
    if Length(AbelianInvariants(tr[1])) < 4 or Length(ab) > Length(AbelianInvariants(tr[1])) then continue; fi;
    c2 := Filtered([1..Length(Ms)], j -> Size(ClosureGroup(Ms[j], tr[1])) = Size(P));
    invN := Cheap(tr[1]);
    for j in c2 do
      mN := Number([1..Length(invN)], i -> invN[i] = Cheap(Ms[j])[i]);
      if mN > best then best := mN; bj := j; btr := tr; fi;
    od;
  od;
  if btr = fail then Print("  no admissible\n"); return; fi;
  Print("  match ", best, "/", Length(Cheap(btr[1])), "\n");
  Print("  N ", Cheap(btr[1]), "\n");
  Print("  M ", Cheap(Ms[bj]), "\n");
  Print("  G ", List(btr[2], i -> AbelianInvariants(maxsub[i])), "\n");
end;
Diag("cand_A.g");
Diag("cand_B.g");
QUIT;
