src:=StringFile("Ltc2_check_orbits.g");;
Read(InputTextString(src{[1..PositionSublist(src,"lo:=LtcEnv")-1]}));
LtcFinish:=function(source,ml,lo,hi)
  local stream,line,row,n;
  Print("INPUT ",source," ",[ml,lo,hi],"\n");
  stream:=InputTextFile(source); n:=0;
  while not IsEndOfStream(stream) do
    line:=ReadLine(stream);
    if line<>fail and StartsWith(line,"KEEP ") then
      row:=EvalString(line{[6..Length(line)]});
      if row[1]>=ml and row[2]>=lo and row[2]<=hi then LtcOrbit(row); n:=n+1; fi;
    fi;
  od;
  CloseStream(stream);
  Print("COMPLETE ",source," ",n," ",Runtime(),"\n");
end;;
LtcFinish("Ltc2_check.out",8,8000,11999);
LtcFinish("Ltc2_check_b.out",8,12000,28000);
LtcFinish("Ltc2_check_c.out",8,28001,56092);
LtcFinish("Ltc2_check_large.out",3,1,2328);
P:=PcGroupCode(42628919786003208806482609451168760830,512);;
if IsomorphismGroups(P,SmallGroup(512,2014))=fail then Error("class-3 id"); fi;
Print("PC MATCH 512#2014\n");
for i in [2014,2041] do
  P:=SmallGroup(512,i);
  Print("DIRECT ",i," ",[NilpotencyClassOfGroup(P),AbelianInvariants(Centre(P)),Size(AutomorphismGroup(P))],"\n");
od;
for n in [1..9] do Print("COUNT ",2^n," ",NrSmallGroups(2^n),"\n"); od;
Print("FINISH COMPLETE\n");
QUIT;
