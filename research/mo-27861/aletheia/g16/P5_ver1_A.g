Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g16/P5_ver1_data.g");;
VPairs := [
  [16,3,[8,4]], [16,3,[16,2]], [16,3,[32]],
  [32,2,[8,2]], [32,6,[16]], [32,9,[8,2]], [32,9,[16]], [32,24,[16]],
  [64,8,[8]], [64,18,[8]], [64,32,[8]], [64,34,[8]], [64,35,[8]],
  [64,67,[8]], [64,90,[8]], [64,91,[8]], [64,99,[8]], [64,123,[8]],
  [128,2,[4,2]], [128,65,[4]], [128,75,[4]] ];;
VRun := function(rng)
  local r,pp,n,P,Z,e,aut,A,ea,m,res;
  res:=[];
  for r in Filtered(V1Data,x->x[1] in rng) do
    pp:=VPairs[r[1]]; n:=pp[1]*Product(pp[3]);
    P:=PcGroupCode(r[4],n);
    Z:=Centre(P); e:=Exponent(Z);
    if Size(P)<>n or IdGroup(P/Z)<>pp{[1,2]} or AbelianInvariants(Z)<>AbelianInvariants(AbelianGroup(pp[3])) then Print("BADTYPE ",r{[1,2]},"\n"); fi;
    aut:=AutomorphismGroup(P);
    if Size(aut)<>r[5] then Print("BADAUT ",r{[1,2]}," ",Size(aut)," ",r[5],"\n"); fi;
    A:=Image(IsomorphismPcGroup(aut));
    ea:=Exponent(Centre(A));
    m:=Minimum(Exponent(Intersection(Z,FrattiniSubgroup(P))),Maximum(AbelianInvariants(P)));
    if ea>m then Print("INEQ1 VIOLATED ",r{[1,2]},"\n"); fi;
    Print("V ",r[1]," ",r[2]," ",Size(A)," ",IsPGroup(A)," ",e," ",m," ",ea,"\n");
  od;
  Print("VDONE ",rng,"\n");
end;;
VRun(VRange);
QUIT;
