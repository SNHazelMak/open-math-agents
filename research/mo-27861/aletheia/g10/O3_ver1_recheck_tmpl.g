dir := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g10/";
out := Concatenation(dir, "O3_ver1_recheck@K@.out");
PrintTo(out, "GAP ", GAPInfo.Version, "\n");
stream := InputTextFile(Concatenation(dir, "O3_ver1_in@K@.txt"));
line := ReadLine(stream);
while line <> fail do
  parts := SplitString(NormalizedWhitespace(line), " ");
  if Length(parts) >= 4 then
    n := Int(parts[1]); i := Int(parts[2]); s := Int(parts[3]); p := Int(parts[4]);
    G := SmallGroup(n, i);
    z := Centre(G);
    if Size(z) <> p then
      AppendTo(out, "NOZ ", n, " ", i, " |Z|=", Size(z), "\n");
    else
      t0 := Runtime();
      A := AutomorphismGroup(G);
      if Size(A) <> s then AppendTo(out, "MISMATCH_AUT ", n, " ", i, " ", Size(A), " vs ", s, "\n"); fi;
      if IsSolvableGroup(A) then P := Image(IsomorphismPcGroup(A)); else P := Image(IsomorphismPermGroup(A)); fi;
      za := Size(Centre(P));
      rk := Number(AbelianInvariants(G), x -> x mod p = 0);
      rkZ := Number(AbelianInvariants(FactorGroup(G, ClosureGroup(DerivedSubgroup(G), z))), x -> x mod p = 0);
      B := AutomorphismGroup(P);
      sb := Size(B);
      verdict := "REJECT";
      if sb = n then
        Q := Image(IsomorphismPermGroup(B));
        if IsomorphismGroups(Q, G) <> fail then verdict := "CYCLE?"; else verdict := "SAMEORDER_NOTISO"; fi;
      fi;
      AppendTo(out, verdict, " ", n, " ", i, " p=", p, " |ZAut|=", za, " rkHom=", rk, " rkV=", rkZ, " |Aut2|=", sb, " ms=", Runtime()-t0, "\n");
    fi;
  fi;
  line := ReadLine(stream);
od;
AppendTo(out, "DONE\n");
QUIT;
