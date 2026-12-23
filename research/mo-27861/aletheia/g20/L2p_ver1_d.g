Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g20/L2p_ver1_lib.g");;
# Lemma (3): exp Z(Aut H) divides gcd(exp Z(H), exp H/H') for noncyclic 2-groups H
bad:=0; cnt:=0;
for n in [2..7] do
  for i in [1..NrSmallGroups(2^n)] do
    H:=SmallGroup(2^n,i);
    if not IsCyclic(H) then
      A:=AutSucc(H); cnt:=cnt+1;
      g:=Gcd(Exponent(Centre(H)),Exponent(H/DerivedSubgroup(H)));
      if g mod Exponent(Centre(A))<>0 then bad:=bad+1; Print("BAD ",[2^n,i],"\n"); fi;
    fi;
  od;
  Print("done ",2^n," cnt=",cnt,"\n");
od;
Print("bad=",bad,"\n");
if bad=0 then Print("VER D PASS\n"); else Print("VER D FAIL\n"); fi;
QUIT;
