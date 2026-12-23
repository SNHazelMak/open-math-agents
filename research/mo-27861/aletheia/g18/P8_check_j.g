Read("../g16/P5_check.g");
Read("../g15/P4_core.g");
LoadPackage("polycyclic");;
SizeScreen([500,100]);;
Lg:=x->LogInt(x,2);;
P8JEnv:=function(s,d)
  if IsBound(GAPInfo.SystemEnvironment.(s)) then return Int(GAPInfo.SystemEnvironment.(s)); fi;
  return d;
end;;
P8JProfiles:=[];
f:=InputTextFile("P8_check_profiles.out");;
while not IsEndOfStream(f) do
  line:=ReadLine(f);
  if line<>fail and StartsWith(line,"PROFILE ") then
    Add(P8JProfiles,EvalString(line{[9..Length(line)]}));
  fi;
od;
CloseStream(f);
P8JTest:=function(p,b,zc)
  local ck,w,c,v,z,d;
  w:=p[3]; c:=p[4]; v:=p[5]; z:=p[2];
  d:=Length(w);
  ck:=p[1]-v+Lg(Product(b))-Lg(Product(w));
  if ck<1 or ck>Lg(Product(c)) or not Embeds(b,w) then return false; fi;
  if Length(c)>ck+d or d>Length(b)+Length(c) then return false; fi;
  if Maximum(zc)>Minimum(2^ck,Maximum(c)) or w[1]>b[1]*c[1] then return false; fi;
  if not Embeds(zc,Concatenation(List(b,x->List(c,y->Gcd(x,y))))) then return false; fi;
  if not Embeds(w,Concatenation(List(b,x->x*c[1]),c)) then return false; fi;
  if Maximum(zc)>b[1] then return false; fi;
  if ck>Lg(HomCount(b,z)) then return false; fi;
  return true;
end;;
P8JKs:=function(p,b,mi,zc)
  local k,c,r,w,z;
  w:=p[3]; c:=p[4]; z:=p[2];
  k:=p[1]-p[5]+Lg(Product(b))-Lg(Product(w));
  if k>Lg(Product(mi)) then return []; fi;
  return Filtered(List(Partitions(k),a->List(a,x->2^x)), r->
   Embeds(r,mi) and Embeds(r,c) and Embeds(zc,Concatenation(List(b,x->List(r,y->Gcd(x,y)))))
   and Embeds(r,Concatenation(List(b,x->List(z,y->Gcd(x,y)))))
   and Length(c)<=Length(r)+Length(w));
end;;
P8JScan:=function(v)
  local profiles,limit,i,J,b,zc,ps,mi,p,c,r,k,raw,stats,cache,key,q,o,zs;
  profiles:=Filtered(P8JProfiles,p->p[5]=v);
  limit:=Maximum(List(profiles,p->Length(p[3])));
  stats:=[0,0,0,0,0,0]; cache:=rec();
  for i in [P8JEnv("P8_LO",1)..P8JEnv("P8_HI",NrSmallGroups(2^v))] do
    J:=SmallGroup(2^v,i);
    b:=Reversed(SortedList(AbelianInvariants(J)));
    if Length(b)>limit then continue; fi;
    stats[1]:=stats[1]+1;
    zc:=AbelianInvariants(Centre(J));
    key:=String([b,zc]);
    if not IsBound(cache.(key)) then cache.(key):=Filtered(profiles,p->P8JTest(p,b,zc)); fi;
    ps:=cache.(key); if Length(ps)=0 then continue; fi;
    stats[2]:=stats[2]+1;
    mi:=AbelianInvariants(Image(IsomorphismPcGroup(TorsionSubgroup(Kernel(
      SchurExtensionEpimorphism(Image(IsomorphismPcpGroup(J))))))));
    ps:=Filtered(ps,p->P8JKs(p,b,mi,zc)<>[]);
    if Length(ps)=0 then continue; fi;
    stats[3]:=stats[3]+1;
    for c in Set(List(ps,p->p[4])) do
      zs:=Filtered(ps,p->p[4]=c);
      raw:=HomCount(mi,c)*HomCount(b,c);
      stats[4]:=stats[4]+1; stats[5]:=stats[5]+raw; stats[6]:=Maximum(stats[6],raw);
      Print("JROW ",[v,i,b,zc,mi,c,raw,List(zs,p->Position(P8JProfiles,p))],"\n");
    od;
  od;
  Print("JDONE ",v," ",stats," ",Runtime(),"\n");
end;;
for v in [P8JEnv("P8_V",2)..P8JEnv("P8_V",8)] do P8JScan(v); od;
QUIT;
