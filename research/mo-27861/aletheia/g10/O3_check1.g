# Filter gap candidates (n i |Aut| p) by |Z(G)|=p.
# Input: O3_gap_ids.txt. Output: O3_check1.out and O3_survivors.txt
idfile := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g10/O3_gap_ids.txt";
outdir := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g10/";
out := Concatenation(outdir, "O3_check1.out");
surv := Concatenation(outdir, "O3_survivors.txt");
PrintTo(out, "GAP ", GAPInfo.Version, " centre filter\n");
PrintTo(surv, "");
stream := InputTextFile(idfile);
line := ReadLine(stream);
nread := 0;
nhit := 0;
while line <> fail do
  parts := SplitString(Chomp(line), " ");
  if Length(parts) >= 4 then
    n := Int(parts[1]);
    i := Int(parts[2]);
    aexp := Int(parts[3]);
    p := Int(parts[4]);
    G := SmallGroup(n, i);
    z := Size(Centre(G));
    nread := nread + 1;
    if z = p then
      nhit := nhit + 1;
      AppendTo(surv, n, " ", i, " ", aexp, " ", p, "\n");
      AppendTo(out, "HIT ", n, " ", i, " p=", p, " |AutExp|=", aexp, "\n");
    fi;
    if nread mod 100 = 0 then
      AppendTo(out, "PROGRESS ", nread, " hits ", nhit, "\n");
    fi;
  fi;
  line := ReadLine(stream);
od;
CloseStream(stream);
AppendTo(out, "DONE read=", nread, " hits=", nhit, "\n");
QUIT;
