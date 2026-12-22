# P6_exact: exact Schur-cover inequality (P4 Step 3) |Aut I||Aut Z| <= 2^9 R on raw survivors.
# Usage: set LIST := [[i,z],...] (m=8), then Read this file.
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g15/P4_core.g");
LoadPackage("autpgrp");;
CosetTableDefaultMaxLimit:=2^28;;
P6Exact:=function(m,list)
  local pr,i,z,I,mul,ar,s,cd,R,res,surv,und;
  surv:=[]; und:=[];
  for pr in list do
    i:=pr[1]; z:=pr[2];
    I:=SmallGroup(2^m,i);
    mul:=AbelianInvariantsMultiplier(I);
    ar:=Size(AutomorphismGroup(I));
    s:=ar*AutZSize(z);
    res:=CALL_WITH_CATCH(CoverData,[I,mul]);
    if res[1]<>true then
      Print("UNDECIDED ",[m,i,z],"\n"); Add(und,pr); continue;
    fi;
    cd:=res[2];
    R:=GoodCount(cd,z);
    Print("EXACT ",[m,i,z,mul,ar,s,R,s<=2^9*R],"\n");
    if s<=2^9*R then Add(surv,pr); fi;
  od;
  Print("EXACTSUMMARY m=",m," tested ",Length(list)," survivors ",Length(surv)," undecided ",Length(und),"\n");
  return surv;
end;;
