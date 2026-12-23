# The four capped traces all pass through D8 with cyclic twist.
src:=StringFile("Ltc2_check_iter.g");;
Read(InputTextString(src{[1..PositionSublist(src,"LtcWalk:=")-1]}));
P:=SmallGroup(8,3);;
for j in [1..6] do
  A:=AutomorphismGroup(P);;
  r:=AbelianInvariants(Centre(P));;
  if not ForAll(r,t->t=2) then Error("centre exponent"); fi;
  s:=Size(A)*Product(r);;
  Print("D8 ",[j,Size(P),r,Size(A),s]," ",Runtime(),"\n");
  if not LtcPower(s) or s>2^18 then break; fi;
  Q:=LtcStep(P,A,[2]);;
  if Size(Q)<>s then Error("order"); fi;
  P:=Q;
od;
Print("DEEP COMPLETE\n");
QUIT;
