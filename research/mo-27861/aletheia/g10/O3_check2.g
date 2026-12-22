# Structural invariants and Z(Aut) order for prime-centre gap hits with |G|<=511.
# Reads O3_survivors.txt. Stops after MAX groups (default all <=511).
outdir := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g10/";
out := Concatenation(outdir, "O3_check2.out");
stream := InputTextFile(Concatenation(outdir, "O3_survivors.txt"));
PrintTo(out, "GAP ", GAPInfo.Version, " Z(Aut) screen |G|<=511\n");
line := ReadLine(stream);
nread := 0;
npass := 0;
while line <> fail do
  parts := SplitString(Chomp(line), " ");
  if Length(parts) >= 4 then
    n := Int(parts[1]);
    i := Int(parts[2]);
    aexp := Int(parts[3]);
    p := Int(parts[4]);
    if n <= 511 then
      t0 := Runtime();
      G := SmallGroup(n, i);
      z := Centre(G);
      zz := Size(Centre(FactorGroup(G, z)));
      zin := Size(Intersection(z, DerivedSubgroup(G)));
      nq := Length(GQuotients(G, CyclicGroup(p)));
      A := AutomorphismGroup(G);
      za := Size(Centre(A));
      nread := nread + 1;
      ms := Runtime() - t0;
      pass := za = p;
      if pass then npass := npass + 1; fi;
      AppendTo(out, n, " ", i, " p=", p, " |Z2/Z|=", zz, " |ZcapG'|=", zin,
        " nquot=", nq, " |ZAut|=", za, " pass=", pass, " ms=", ms, "\n");
    fi;
  fi;
  line := ReadLine(stream);
od;
CloseStream(stream);
AppendTo(out, "DONE screened=", nread, " passZAut=", npass, "\n");
QUIT;
