Bases9:=function(ids)
  local i,D,A,ab,l,s,n,m;
  n:=0; m:=0; l:=0;
  for i in ids do
    if Runtime()-start9>cap9 then Print("LIMIT ",i," ",n," ",m," ",l,"\n"); return; fi;
    D:=SmallGroup(256,i); n:=n+1; ab:=AbelianInvariants(D);
    if Maximum(ab)=2 or Product(ab)=256 then continue; fi;
    if not ForAny(Collected(ab),x->x[2]>=2) then continue; fi;
    m:=m+1;
    A:=AutomorphismGroup(D); s:=Size(A);
    if s mod 12=0 then
      l:=l+1;
      Print("BASE ",i," ",s," ",ab," ",AbelianInvariants(DerivedSubgroup(D)),"\n");
    fi;
    if m mod 250=0 then Print("VISITED ",i," ",n," ",m," ",l," ",Runtime()-start9,"\n"); fi;
  od;
  Print("ALLDONE ",n," ",m," ",l," ",Runtime()-start9,"\n");
end;;
