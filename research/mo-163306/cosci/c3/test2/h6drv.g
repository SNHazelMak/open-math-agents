SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/evolve/evaluate.g");;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/cosci/c3/test2/h6lib.g");;
H6Summ := function(n, out)
  local hist;
  hist := function(f) return Collected(List(out, x -> f(x[2]))); end;
  Print("SUMM ", n, " markings ", Length(out), "\n");
  Print(" aN ", hist(r -> r.aN), "\n");
  Print(" aN,aM ", hist(r -> [r.aN, r.aM]), "\n");
  Print(" extAllPos ", hist(r -> ForAll(r.ext, e -> e > 0)), " extEqual ", hist(r -> Length(Set(r.ext)) = 1), "\n");
  Print(" TPinM ", hist(r -> r.TPinM), " invK-M ", hist(r -> r.invKminusM), "\n");
  Print(" identityOK ", hist(r -> r.identityOK), " TPD=K ", hist(r -> r.TPDeqK), " #ext>0,TPD=K ", hist(r -> [Number(r.ext, e -> e > 0), r.TPDeqK]), "\n");
  Print(" guard ", hist(r -> r.guard), "\n");
  Print(" guard,TPinM,t4inH ", Collected(List(Filtered(out, x -> x[2].loc), x -> [x[2].TPinM, x[2].t4inH])), "\n");
  Print(" guard S,Sfixed ", Collected(List(Filtered(out, x -> x[2].loc), x -> [x[2].S, x[2].Sfixed])), "\n");
  Print(" nCanon,extpos ", Collected(List(Filtered(out, x -> x[2].loc), x -> [x[2].nCanon, Number(x[2].ext, e->e>0)])), "\n");
 Print(" loc HisoL ", Collected(List(Filtered(out, x -> x[2].loc), x -> x[2].HisoL)), " KH ", Collected(List(Filtered(out, x -> x[2].loc), x -> x[2].KH)), "\n");
 Print(" Gpairs ", hist(r -> Length(r.Gpairs)), " Epairs ", hist(r -> Length(r.Epairs)), "\n");
end;;

