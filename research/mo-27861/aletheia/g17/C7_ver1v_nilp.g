LoadPackage("autpgrp");;
for m in [4,5,6,7] do
  q:=2^(m-2);
  W:=DirectProduct(DihedralGroup(IsPcGroup,8),CyclicGroup(IsPcGroup,q),CyclicGroup(IsPcGroup,2));
  H:=Image(IsomorphismPcGroup(AutomorphismGroup(W)));
  Print("H2 m=",m," |H2|=",Size(H),"\n");
  A:=AutomorphismGroupNilpotentGroup(H);
  Print("NILP m=",m," |Aut H2|=",Size(A)," factors=",Collected(Factors(Size(A))),"\n");
od;
QUIT_GAP(0);;
