Start8 := IO_gettimeofday().tv_sec;;
Bases8 := function(n,ids)
  local i,D,A,s;
  for i in ids do
    if IO_gettimeofday().tv_sec - Start8 > 410 then Print("LIMIT ", i,"\n"); return; fi;
    D := SmallGroup(n,i);
    if IsAbelian(D) or RankPGroup(D)<3 or Size(DerivedSubgroup(D))>n/8 then continue; fi;
    A := AutomorphismGroup(D);
    s := Size(A);
    if s mod 3 = 0 then
      Print("BASE ",i," ",s," ",AbelianInvariants(D)," ",AbelianInvariants(DerivedSubgroup(D)),"\n");
    fi;
  od;
  Print("ALLDONE ",n," ",Length(ids)," ",IO_gettimeofday().tv_sec - Start8,"\n");
end;;
