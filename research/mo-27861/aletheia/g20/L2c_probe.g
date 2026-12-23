LoadPackage("autpgrp");;
for abc in [[128,4,2],[256,4,2],[64,8,2],[128,8,2],[128,4,4]] do
  A:=AbelianGroup(IsPcGroup,abc);
  U:=AutomorphismGroup(A);
  reps:=Filtered(List(ConjugacyClasses(U),Representative),x->Order(x)<=2);
  Print("TYPE ",abc," u=",Size(U)," invclasses=",Length(reps),"\n");
od;
QUIT;
