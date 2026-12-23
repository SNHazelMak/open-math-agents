for spec in [[32,[16]],[64,[16,32]],[243,[81]],[729,[81,243]]] do
  c3:=0; c4:=0;
  for i in [1..NumberSmallGroups(spec[1])] do
    P:=SmallGroup(spec[1],i);
    for K in NormalSubgroups(P) do
      if Index(P,K) in spec[2] then
        F:=P/K; c:=NilpotencyClassOfGroup(F);
        if c=3 then c3:=c3+1; elif c>3 then c4:=c4+1; fi;
      fi;
    od;
  od;
  Print(spec," class3=",c3," class>=4=",c4,"\n");
od;
QUIT_GAP(0);
