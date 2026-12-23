SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("aletheia/r9_yes/cand_R53066.g");;
Read("evolve/evaluate.g");;
trip:=function(x,y,z) return Comm(Comm(x,y),z); end;;
eq:=function(g)
 local u,x,y,z,d,b,c1,c2,l3;
 u:=MinimalGeneratingSet(g);
 d:=DerivedSubgroup(g); b:=FrattiniSubgroup(g);
 l3:=CommutatorSubgroup(d,g);
 Assert(0,Exponent(l3)<=2 and IsAbelian(d) and Exponent(d)<=4);
 Assert(0,IsAbelian(b) and IsSubset(Centre(g),Agemo(g,2,2)));
 c1:=Centralizer(g,d);
 c2:=UpperCentralSeries(g); c2:=c2[Maximum(1,Length(c2)-2)];
 Assert(0,IsSubset(c1,c2) and IsSubset(c2,b));
 for x in u do
  for y in u do
   Assert(0,Comm(x^2,y)=Comm(x,y)^2*trip(x,y,x));
   Assert(0,Comm(x,y^2)=Comm(x,y)^2*trip(x,y,y));
   for z in u do
    Assert(0,IsOne(trip(x,y,z)*trip(y,z,x)*trip(z,x,y)));
   od;
  od;
 od;
 for x in AsList(g) do
  Assert(0,(x in c2)=ForAll(u,y->ForAll(u,z->IsOne(trip(x,y,z)))));
  Assert(0,(x in c1)=ForAll(u,y->ForAll(u,z->IsOne(trip(y,z,x)))));
 od;
 return [1,Size(g),Length(u)^3];
end;;
scan:=function(g)
 local ab,out,n,ms,tt,m,i,w,d,km,kn,pm,pn;
 out:=[0,0,0,0,0,0,0];
 ab:=AbelianInvariants(g);
 if Length(ab)<3 or Length(ab)>5 or Number(ab,z->z=4)<>1 or Maximum(ab)>4 or NilpotencyClassOfGroup(g)<>3 then return out; fi;
 out{[1..3]}:=eq(g);
 tt:=EvTriples(g); ms:=EvKernelsToC4(g);
 for n in List(tt[2],z->z[1]) do
  for m in ms do
   if Index(g,Intersection(n,m))<>16 then continue;fi;
   out[4]:=out[4]+1;
   d:=Intersection(n,m); w:=FrattiniSubgroup(g);
   pm:=Intersection(m,w); pn:=Intersection(n,w);
   Assert(0,pm=DerivedSubgroup(g) and pn=w);
   Assert(0,Index(n,pn)=2^(Length(ab)-2) and Index(m,pm)=2^(Length(ab)-1));
   km:=UpperCentralSeries(m);kn:=UpperCentralSeries(n);
   km:=km[Maximum(1,Length(km)-2)]; kn:=kn[Maximum(1,Length(kn)-2)];
   Assert(0,IsSubset(km,pm) and IsSubset(kn,pn));
   if Size(km)<>Size(kn) then continue;fi;
   out[5]:=out[5]+1;
   Assert(0,Size(km)>Size(pm));
   if Index(n,kn)=2^(Length(ab)-2) then
    out[6]:=out[6]+1;
    Assert(0,kn=w and IsAbelian(kn));
    if IsAbelian(km) then out[7]:=out[7]+1; fi;
   fi;
  od;
 od;
 return out;
end;;
for size in [16,32,64,128,256,512] do
 ids:=[1..Minimum(NumberSmallGroups(size),2000)];
 if size>=256 then
  ids:=Set(Concatenation([1..300],List([1..1700],i->QuoInt(NumberSmallGroups(size)*i,1700))));
 fi;
 counts:=List([1..7],x->0);
 for id in ids do
  counts:=counts+scan(SmallGroup(size,id));
  if counts[1]>=22 then break;fi;
 od;
 Print("order ",size," ",counts,"\n");
od;
orig:=Marking9();;
Print("seed ",eq(orig[1])," marked kernels ",List(orig{[2,3]},eq),"\n");
QUIT;
