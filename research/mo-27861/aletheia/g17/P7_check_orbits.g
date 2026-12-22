# Run in g17. P7_FILE (small, 8a, 9a, ...) and optional P7_START/P7_END
# select a scan log and a subset of quotient indices.
Read("../g16/P5_check.g");
CosetTableDefaultMaxLimit:=2^26;;
P7Range:=function(m)
  if IsBound(GAPInfo.SystemEnvironment.P7_START) and m<Int(GAPInfo.SystemEnvironment.P7_START) then return false; fi;
  if IsBound(GAPInfo.SystemEnvironment.P7_END) and m>Int(GAPInfo.SystemEnvironment.P7_END) then return false; fi;
  return true;
end;;
P7Classify:=function(row)
  local m,i,z,I,Z,e,c,t,sizes,o,P,A,B,ea,eb,r,hit;
  m:=row[1]; i:=row[2]; z:=row[3];
  if not P7Range(i) then return; fi;
  Print("PAIR ",[m,i,z],"\n");
  I:=SmallGroup(2^m,i); Z:=AbelianGroup(z); e:=Exponent(Z);
  c:=P5Cover(I,Maximum(e,Maximum(row[6])));
  t:=P5Orbits(c,Z);
  if t.both<>row[8] or Length(t.good)<>row[10]*t.h then Error("mass or Aut mismatch"); fi;
  sizes:=List(t.orbs,Length);
  if IsBound(GAPInfo.SystemEnvironment.P7_DIRECT) then
    o:=t.orbs[Position(sizes,Maximum(sizes))];
    P:=P5Build(c,Z,t.good[Minimum(o)]);
    r:=Size(AutomorphismGroup(P));
    if r*Length(o)<>t.h*t.both or Size(P)<>Size(I)*Size(Z)
       or IdGroup(P/Centre(P))<>[2^m,i] then Error("direct check"); fi;
    Print("DIRECT ",[m,i,z,Size(P),CodePcGroup(P),r],"\n");
  fi;
  hit:=0;
  for o in t.orbs do
    if t.h*t.both<>1024*Length(o) then continue; fi;
    hit:=hit+1;
    P:=P5Build(c,Z,t.good[Minimum(o)]);
    if Size(AutomorphismGroup(P))<>1024 then Error("incorrect Aut"); fi;
    A:=AutSucc(P); ea:=Exponent(Centre(A)); eb:=fail;
    if ea=e then B:=AutSucc(A); eb:=Exponent(Centre(B)); fi;
    Print("HIT ",[m,i,z,Minimum(o),CodePcGroup(P),Size(P),e,ea,eb],"\n");
    if ea=e and eb=e then Print("OPEN ",[m,i,z,Minimum(o)],"\n"); fi;
  od;
  Print("ORBITS ",[m,i,z,Length(t.good),Length(sizes),Maximum(sizes),t.h*t.both/1024,hit],"\n");
end;;
file:=GAPInfo.SystemEnvironment.P7_FILE;;
stream:=InputTextFile(Concatenation("P7_check_",file,".out"));;
while not IsEndOfStream(stream) do
  line:=ReadLine(stream);
  if line<>fail and StartsWith(line,"KEEP ") then
    P7Classify(EvalString(line{[6..Length(line)]}));
  fi;
od;
CloseStream(stream);
Print("ORBIT COMPLETE ",file,"\n");
QUIT;
