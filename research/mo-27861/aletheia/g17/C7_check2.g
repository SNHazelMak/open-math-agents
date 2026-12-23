Read("../screenlib.g");;
ScreenSelfTest();;
for m in [7..9] do
  q:=2^(m-2);
  W:=DirectProduct(DihedralGroup(IsPcGroup,8),
                   AbelianGroup(IsPcGroup,[q,2]));
  A2:=AutomorphismGroup(W);
  H2:=Image(IsomorphismPcGroup(A2));
  Print("TOWER m=",m," Porder=",2^(m+2),
        " H1order=",Size(W)," H2order=",Size(H2),
        " H1class=",NilpotencyClassOfGroup(W),
        " H1centre=",AbelianInvariants(Centre(W)),"\n");
  if m<=8 then
    R3:=AutomorphismGroupPGroup(H2);
    Print("CAP m=",m," H3order=",R3.size,
          " factors=",Collected(Factors(R3.size)),"\n");
  else
    Print("CAP m=",m," stopAt=H2 reason=",Size(H2)>2^16,"\n");
  fi;
od;
ScreenPass();;
