# Input: Ltc2_check.out. Optional environment variables LTC_M, LTC_H, LTC_LO, LTC_HI.
Read("../g16/P5_check.g");
Read("../g15/P4_core.g");
LoadPackage("polycyclic");;
Read("../g18/P8_check_pc.g");
SizeScreen([500,100]);;
LtcEnv:=function(s,d)
  if IsBound(GAPInfo.SystemEnvironment.(s)) then return Int(GAPInfo.SystemEnvironment.(s)); fi;
  return d;
end;;
LtcGood:=function(I,z,mi)
  local q,ep,ki,K,kg,ord,b,bt,lifts,rows,rr,h,vals,val,j,base,zero,good;
  q:=IsomorphismPcpGroup(I); ep:=SchurExtensionEpimorphism(Image(q));
  ki:=IsomorphismPcGroup(TorsionSubgroup(Kernel(ep))); K:=Image(ki);
  kg:=IndependentGeneratorsOfAbelianGroup(K); ord:=List(kg,Order);
  if SortedList(ord)<>SortedList(mi) then Error("multiplier"); fi;
  lifts:=List(GeneratorsOfGroup(Image(q)),x->PreImagesRepresentative(ep,x));
  rows:=[];
  for b in Filtered(AsList(Centre(I)),x->Order(x)=2) do
    bt:=PreImagesRepresentative(ep,Image(q,b));
    rr:=Set(List(lifts,x->IndependentGeneratorExponents(K,Image(ki,Comm(bt,x)))));
    rr:=Filtered(rr,r->not ForAll(r,v->v=0));
    if IsEmpty(rr) then return 0; fi;
    Add(rows,rr);
  od;
  j:=[1..Length(z)];
  base:=List(ord,k->Cartesian(List(z,a->[0,a/Gcd(k,a)..a-a/Gcd(k,a)])));
  good:=0;
  for h in Cartesian(base) do
    if ForAll(rows,r->ForAny(r*h,v->ForAny(j,t->v[t] mod z[t]<>0))) then
      good:=good+1;
    fi;
  od;
  return good;
end;;
LtcOrbit:=function(row)
  local m,i,z,w,c,mi,a,raw,I,Z,bound,s,r,h,t,cv,sizes,min,o,P,gain,au;
  m:=row[1]; i:=row[2]; z:=row[3]; w:=row[4]; c:=row[5]; mi:=row[6]; a:=row[7]; raw:=row[8];
  if Product(w)=2^m then Print("CLASS2 ",[m,i,z],"\n"); return; fi;
  I:=SmallGroup(2^m,i); Z:=AbelianGroup(z);
  bound:=1024/2^Length(z); s:=a*AutZSize(z); h:=HomCount(w,z);
  r:=LtcGood(I,z,mi);
  if s>bound*r then Print("REJECT ",[m,i,z,r],"\n"); return; fi;
  Print("LIFT ",[m,i,z,r,s,h],"\n");
  cv:=P5Cover(I,Maximum(Maximum(z),Maximum(mi)));
  t:=P5Orbits(cv,Z);
  if t.both<>s or t.h<>h or Length(t.good)<>r*h then Error("mass mismatch"); fi;
  sizes:=List(t.orbs,Length); min:=h*s/Maximum(sizes);
  for o in t.orbs do
    au:=h*s/Length(o);
    if 2^LogInt(au,2)<>au or au>bound then continue; fi;
    P:=P5Build(cv,Z,t.good[Minimum(o)]);
    if Size(P)<>2^m*Product(z) or IdGroup(P/Centre(P))<>[2^m,i] or Size(AutomorphismGroup(P))<>au then Error("direct check"); fi;
    gain:=List([[2],[4],[2,2]],a->HomCount(a,z)*au/Size(P));
    Print("FOUND ",[m,i,z,Minimum(o),CodePcGroup(P),au,gain],"\n");
  od;
  Print("ORBITS ",[m,i,z,Length(t.good),Length(sizes),min]," ",Runtime(),"\n");
end;;
lo:=LtcEnv("LTC_LO",1);; hi:=LtcEnv("LTC_HI",56092);;
ml:=LtcEnv("LTC_M",2);; mh:=LtcEnv("LTC_H",8);;
if IsBound(GAPInfo.SystemEnvironment.LTC_SOURCE) then
  stream:=InputTextFile(GAPInfo.SystemEnvironment.LTC_SOURCE);;
else
  stream:=InputTextFile("Ltc2_check.out");;
fi;
while not IsEndOfStream(stream) do
  line:=ReadLine(stream);
  if line<>fail and StartsWith(line,"KEEP ") and EndsWith(line,"]\n") then
    row:=EvalString(line{[6..Length(line)]});
    if row[1]>=ml and row[1]<=mh and row[2]>=lo and row[2]<=hi then LtcOrbit(row); fi;
  fi;
od;
CloseStream(stream);
Print("COMPLETE ",[ml,mh,lo,hi]," ",Runtime(),"\n");
QUIT;
