Read("census.g");
for n in [8,16,32,64,128,256] do
  aut:=CensusOrders(n); stat:=rec();
  for i in [1..NrSmallGroups(n)] do
    g:=SmallGroup(n,i);
    if IsAbelian(g) then continue; fi;
    z:=Center(g); o:=aut[i]*Size(z)/n;
    if not IsInt(o) then Error("nonint"); fi;
    key:=Concatenation("o",String(o),"_e",String(Exponent(z)));
    if not IsBound(stat.(key)) then stat.(key):=0; fi;
    stat.(key):=stat.(key)+1;
    if o<=2 or (o<=4 and Exponent(z)>=4) then Print("LOW ",n," ",i," out=",o," Z=",AbelianInvariants(z)," W=",AbelianInvariants(g/DerivedSubgroup(g))," cls=",NilpotencyClassOfGroup(g),"\n"); fi;
  od;
  Print("ORDER ",n," ",stat,"\n");
od;
QUIT;
