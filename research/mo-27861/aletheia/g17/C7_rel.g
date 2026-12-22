P:=SmallGroup(512,2014);;
pcs:=SpecialPcgs(P);; a:=pcs[1];; b:=pcs[2];;
z := First(Elements(Centre(P)), x->Order(x)=64);;
Print("a ord ",Order(a)," b ord ",Order(b)," z ord ",Order(z),"\n");;
for pair in [["a^2",a^2],["b^-1ab",b*a*b],["bab*a",b*a*b*a],["[a,b]",Comm(a,b)],["zrel",z]] do
  Print(pair[1]," ",ExponentsOfPcElement(pcs,pair[2]),"\n");
od;
for i in [0..63] do
  q:=z^i*a^(-1);;
  if q=b*a*b then Print("bab=z^",i," a^-1\n"); fi;
od;
for i in [0..63] do
  if a^i*b*a*b in Centre(P) then
    Print("bab*a^",i," central; zexp ",First([0..63],j->z^j=a^i*b*a*b),"\n");
  fi;
od;
QUIT_GAP(0);;
