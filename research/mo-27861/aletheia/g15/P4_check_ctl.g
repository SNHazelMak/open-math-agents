# P4 control run: reproduce the P3 (bound 2^8) numbers and cross-check Moebius vs brute force.
Read("P4_core.g");
ctl:=[[32,9,[16],1],[64,67,[8],8],[64,69,[8],2],[128,75,[4],2],[128,611,[4],4],[32,2,[8,2],24]];;
bad:=0;;
for c in ctl do
  I:=SmallGroup(c[1],c[2]);
  cd:=CoverData(I,AbelianInvariantsMultiplier(I));
  r1:=GoodCount(cd,c[3]); r2:=GoodBrute(I,c[3]);
  Print("control ",c," moebius=",r1," brute=",r2,"\n");
  if r1<>c[4] or r2<>c[4] then bad:=bad+1; fi;
od;
# random cross-checks Moebius vs brute force
cnt:=0;;
for m in [4..6] do
  for i in [1..NrSmallGroups(2^m)] do
    I:=SmallGroup(2^m,i);
    if IsAbelian(I) then continue; fi;
    mul:=AbelianInvariantsMultiplier(I);
    for z in [[4],[8],[4,2],[4,4]] do
      if HomCount(mul,z)>2048 then continue; fi;
      cd:=CoverData(I,mul);
      r1:=GoodCount(cd,z); r2:=GoodBrute(I,z); cnt:=cnt+1;
      if r1<>r2 then Print("MISMATCH ",[m,i,z,r1,r2],"\n"); bad:=bad+1; fi;
    od;
  od;
od;
Print("crosschecks ",cnt," bad ",bad,"\n");
for m in [5..7] do
  res:=P4Search(8,m,[1..NrSmallGroups(2^m)],false);
  Print("QMAX=8 m=",m," stats ",res[1],"\n");
od;
Print("DONE\n");
QUIT;
