# Verifier check: orbit-stabilizer mass test of P7's multiplier count R
# (SchurExtensionEpimorphism path + GoodCount) against the SmallGroups catalogue.
# For each (I,Z) the sum over all P with Z(P)=Z, P/Z(P)=I of |Aut I||Aut Z|/|Aut P|
# must equal R.  Env VER_N = order of P, VER_ZMIN = minimum centre order.
Read("../g15/P4_core.g");
LoadPackage("polycyclic");;
LoadPackage("autpgrp");;
SizeScreen([400,50]);;
P7Rows:=function(q,ep,kiso)
  local k,kg,basis,lifts,rows,b,bt;
  k:=Image(kiso); kg:=IndependentGeneratorsOfAbelianGroup(k);
  basis:=Pcgs(Omega(Centre(Source(q)),2,1));
  lifts:=List(GeneratorsOfGroup(Image(q)),x->PreImagesRepresentative(ep,x));
  rows:=[];
  for b in basis do
    bt:=PreImagesRepresentative(ep,Image(q,b));
    Add(rows,List(lifts,x->IndependentGeneratorExponents(k,Image(kiso,Comm(bt,x)))));
  od;
  return [List(kg,Order),rows,Length(basis)];
end;;
RFor:=function(I,z)
  local q,ep,kiso;
  q:=IsomorphismPcpGroup(I);
  ep:=SchurExtensionEpimorphism(Image(q));
  kiso:=IsomorphismPcGroup(TorsionSubgroup(Kernel(ep)));
  return GoodCount(P7Rows(q,ep,kiso),z);
end;;
N:=Int(GAPInfo.SystemEnvironment.VER_N);;
ZMIN:=Int(GAPInfo.SystemEnvironment.VER_ZMIN);;
data:=rec();; keys:=[];;
for i in [1..NrSmallGroups(N)] do
  P:=SmallGroup(N,i);
  if IsAbelian(P) then continue; fi;
  ZP:=Centre(P);
  if Size(ZP)<ZMIN then continue; fi;
  I:=P/ZP; id:=IdGroup(I); z:=Reversed(SortedList(AbelianInvariants(ZP)));
  key:=String([id,z]);
  if not IsBound(data.(key)) then
    data.(key):=[id,z,0,0,Size(AutomorphismGroup(SmallGroup(id[1],id[2])))*AutZSize(z)];
    Add(keys,key);
  fi;
  a:=Size(AutomorphismGroup(P));
  data.(key)[3]:=data.(key)[3]+data.(key)[5]/a;
  data.(key)[4]:=data.(key)[4]+1;
od;
bad:=0;;
for key in keys do
  d:=data.(key);
  r:=RFor(SmallGroup(d[1][1],d[1][2]),d[2]);
  if r<>d[3] then bad:=bad+1; Print("MISMATCH ",d," R=",r,"\n"); fi;
od;
Print("MASS ",N," zmin ",ZMIN," keys ",Length(keys)," types ",Sum(keys,k->data.(k)[4])," mismatches ",bad,"\n");
QUIT;
