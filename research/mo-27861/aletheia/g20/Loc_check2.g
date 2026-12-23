Read("../screenlib.g");;
ScreenSelfTest();
LocInfo := function(G)
  local pc, i, j, a, b, c;
  pc := Pcgs(G);
  Print("n,c,Z,U,W,D ", Size(G)," ",NilpotencyClassOfGroup(G)," ",
    AbelianInvariants(Centre(G))," ",AbelianInvariants(G)," ",
    AbelianInvariants(G/Centre(G))," ",AbelianInvariants(Intersection(Centre(G),DerivedSubgroup(G))),"\n");
  if Size(G)>3^12 then return; fi;
  Print("PC power and commutator list\n");
  for i in [1..Length(pc)] do
    a:=pc[i]; c:=a^3;
    if not IsOne(c) then Print(i,"^3=",ExponentsOfPcElement(pc,c),"\n"); fi;
    for j in [1..i-1] do
      b:=pc[j]; c:=Comm(a,b);
      if not IsOne(c) then Print(i,",",j,"=",ExponentsOfPcElement(pc,c),"\n"); fi;
    od;
  od;
end;;
for pair in [[729,92],[2187,119],[2187,265],[2187,283],[2187,300],[2187,383]] do
  Print("seed=",pair,"\n");
  H:=SmallGroup(pair[1],pair[2]);;
  for depth in [0..4] do
    LocInfo(H);
    if Size(H)>3^14 then break; fi;
    A:=AutomorphismGroup(H);
    Print("step ",depth," successor order ",Size(A),"\n");
    if Set(FactorsInt(Size(A)))<>[3] or Size(A)>3^20 then break; fi;
    H:=Image(IsomorphismPcGroup(A));
  od;
od;
Print("CHECK 2 END\n");
QUIT_GAP(0);
