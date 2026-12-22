LoadPackage("autpgrp");
P7Orders:=function(n)
  local d,a,file,f,t,r,i;
  d:=Directory("../../search/out"); a:=[];
  for file in DirectoryContents(d) do
    if StartsWith(file,Concatenation("ag_",String(n),"_")) and EndsWith(file,".txt") then
      f:=InputTextFile(Filename(d,file));
      while not IsEndOfStream(f) do
        t:=ReadLine(f);
        if t=fail then break; fi;
        r:=SplitString(t," \r\n"); i:=Int(r[2]);
        a[i]:=Int(r[4]);
      od;
      CloseStream(f);
    fi;
  od;
  return a;
end;;
rs:=RandomSource(IsMersenneTwister,20261222);
bad:=0;
for n in [128,256] do
  a:=P7Orders(n); cnt:=0;
  while cnt<[0,40,25][LogInt(n,2)-5] do
    i:=Random(rs,1,NrSmallGroups(n));
    G:=SmallGroup(n,i);
    if IsAbelian(G) then continue; fi;
    cnt:=cnt+1;
    s:=Size(AutomorphismGroup(G));
    if s<>a[i] then bad:=bad+1; Print("CENSUSBAD ",n," ",i," ",s," ",a[i],"\n"); fi;
  od;
  Print("CENSUS ",n," checked ",cnt," bad ",bad,"\n");
od;
rb:=0;
for k in [1..150] do
  i:=Random(rs,60904,NrSmallGroups(512));
  if RankPGroup(SmallGroup(512,i))<4 then rb:=rb+1; Print("RANKBAD hi ",i,"\n"); fi;
od;
for k in [1..100] do
  i:=Random(rs,1,60903);
  if RankPGroup(SmallGroup(512,i))>3 then rb:=rb+1; Print("RANKBAD lo ",i,"\n"); fi;
od;
for i in [60900..60910] do Print("R ",i," ",RankPGroup(SmallGroup(512,i)),"\n"); od;
Print("RANK512 bad ",rb,"\n");
QUIT;
