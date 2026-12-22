# C4_rev_check.g: supplementary checks for C4_rev.md.
# (i) m=4..6: IdGroup(Aut P_m) = IdGroup(D8 x C_q x C_2);
# (ii) m=4..8: |Aut(D8 x C_q x C_2)| = 1024 q computed directly;
# (iii) exploratory: |Aut^3 P_m| = |Aut(Aut(D8 x C_q x C_2))| for m=4..8.
LoadPackage("autpgrp");;
Pm := function(m)
  local n,q,F,G;
  n := 2^m; q := n/4; F := FreeGroup("a","b","t");
  G := F / [F.1^n, F.2^2, F.3^2, Comm(F.1,F.2),
            F.1^F.3/(F.1^(q+1)*F.2), F.2^F.3/(F.1^(2*q)*F.2)];
  return Image(IsomorphismPcGroup(G));
end;
for m in [4..8] do
  q := 2^(m-2);
  W := DirectProduct(DihedralGroup(IsPcGroup,8),AbelianGroup(IsPcGroup,[q,2]));
  if m <= 6 then
    H := Image(IsomorphismPcGroup(AutomorphismGroup(Pm(m))));
    Print("m=",m," IdGroup(AutP)=",IdGroup(H)," IdGroup(D8xCqxC2)=",IdGroup(W),"\n");
  fi;
  A2 := AutomorphismGroup(W);
  Print("m=",m," |Aut(D8xCqxC2)|=",Size(A2)," =1024q: ",Size(A2)=1024*q,"\n");
  H2 := Image(IsomorphismPcGroup(A2));
  R3 := AutomorphismGroupPGroup(H2);
  Print("m=",m," |Aut^3 P|=",R3.size," factors=",Collected(Factors(R3.size)),
        " |P|=2^",m+2," time=",Runtime(),"\n");
od;
Print("DONE\n");
QUIT;

