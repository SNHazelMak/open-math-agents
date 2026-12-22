# N1 check 1: all centreless K with |K| <= 120; Sylow subgroups of Q = K/gamma_inf(K).
SizeScreen([200,100]);;
Print("GAP ",GAPInfo.Version,"\n");
RunK:=function()
  local n,i,K,D,Q,p,S,types,nonab,cnt,key,complete;
  types:=rec(); nonab:=[]; cnt:=0; complete:=0;
  for n in [2..120] do
    if IsPrimePowerInt(n) then continue; fi;
    for i in [1..NrSmallGroups(n)] do
      K:=SmallGroup(n,i);
      if Size(Centre(K))>1 then continue; fi;
      cnt:=cnt+1;
      D:=LowerCentralSeries(K); D:=D[Length(D)];
      Q:=K/D;
      for p in PrimeDivisors(Size(Q)) do
        S:=SylowSubgroup(Q,p);
        key:=String(IdGroup(S));
        if not IsBound(types.(key)) then types.(key):=0; fi;
        types.(key):=types.(key)+1;
        if not IsAbelian(S) then Add(nonab,[[n,i],p,IdGroup(S),StructureDescription(K)]); fi;
      od;
    od;
  od;
  Print("centreless K (non-prime-power) of order <= 120: ",cnt,"\n");
  Print("Sylow types of Q (IdGroup : count): ",List(RecNames(types),x->[x,types.(x)]),"\n");
  Print("K with nonabelian Sylow in Q: ",nonab,"\n");
  Print("DONE\n");
end;;
RunK();
QUIT;
