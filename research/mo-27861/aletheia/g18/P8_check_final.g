Read("../g16/P5_check.g");
if IsBound(GAPInfo.SystemEnvironment.P8_PC) then
  LoadPackage("polycyclic"); Read("P8_check_pc.g");
fi;
SizeScreen([500,100]);;
CosetTableDefaultMaxLimit:=2^26;;
P8Final:=function(row)
  local id,p,z,i,c,t,sz,au;
  id:=row[1]; p:=row[2]; z:=AbelianGroup(p[2]); i:=PcGroupCode(row[8],2^p[1]);
  Print("FINAL START ",id," ",p,"\n");
  c:=P5Cover(i,Maximum(Exponent(z),Maximum(row[3])));
  t:=P5Orbits(c,z);
  if t.both<>row[5] or Length(t.good)<>row[7]*t.h then Error("mass or Aut"); fi;
  sz:=Maximum(List(t.orbs,Length)); au:=t.both*t.h/sz;
  Print("FINAL ",[id,Length(t.good),Length(t.orbs),sz,au],"\n");
  if au<4096 then Print("CHECK ",row,"\n"); fi;
end;;
for file in SplitString(GAPInfo.SystemEnvironment.P8_BATCH,",") do
  f:=InputTextFile(Concatenation("P8_check_lift_",file,".out"));
  while not IsEndOfStream(f) do
    line:=ReadLine(f);
    if line<>fail and StartsWith(line,"LKEEP ") then
      P8Final(EvalString(line{[7..Length(line)]}));
    fi;
  od;
  CloseStream(f);
  Print("FINAL DONE ",file,"\n");
od;
QUIT;
