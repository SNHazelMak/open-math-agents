# Run in g17; P7_M, P7_LO, P7_HI select a resumable interval.
Read("../g15/P4_core.g");
LoadPackage("polycyclic");;
SizeScreen([500,50]);;
P7Env:=function(s,d)
  if IsBound(GAPInfo.SystemEnvironment.(s)) then return Int(GAPInfo.SystemEnvironment.(s)); fi;
  return d;
end;;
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
        if Int(r[1])<>n or IsBound(a[i]) then Error("census"); fi;
        a[i]:=Int(r[4]);
      od;
      CloseStream(f);
    fi;
  od;
  if Length(a)<>NrSmallGroups(n) or not IsDenseList(a) then Error("census incomplete"); fi;
  return a;
end;;

P7Cheap:=function(m,w,c)
  local z,n,e,u,o,w0,hv,h,t0,tests,out;
  u:=LogInt(Product(c),2); o:=10-m; out:=[];
  for z in ZList(7) do
    n:=LogInt(Product(z),2); e:=Maximum(z);
    if n<o or (m<=4 and n>o) then continue; fi;
    w0:=ShallowCopy(w); w0[1]:=Maximum(w[1],e);
    t0:=LogInt(HomCount(w0,z),2);
    if t0>u+o then continue; fi;
    hv:=Concatenation(List(w,x->List(z,y->Gcd(x,y))));
    h:=LogInt(Product(hv),2);
    if not Embeds(c,hv) or h>=n+u or (Length(z)=1 and w[1]<4) then continue; fi;
    tests:="pass";
    if t0-h>=o then tests:="Webb";
    elif h=u+o then tests:="Phi";
    elif Length(z)=1 and t0=u+o then
      if n=o then tests:="tie"; else tests:="Phi"; fi;
    fi;
    Add(out,[z,tests]);
  od;
  return out;
end;;

# SchurExtensionEpimorphism has a central kernel with finite torsion part M.
# Evaluate commutators in this part, as inputs to P4's Smith/Moebius count.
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
P7Scan:=function(m,lo,hi)
  local a,stats,profiles,i,g,c,w,key,ep,mi,q,kiso,cd,fr,row,z,s,raw,r;
  if m=9 then a:=[]; else a:=P7Orders(2^m); fi;
  profiles:=rec(); stats:=[0,0,0,0,0,0,0,0,0];
  for i in [lo..hi] do
    if i mod 500=0 then Print("AT ",m," ",i," ",stats," ms ",Runtime(),"\n"); fi;
    g:=SmallGroup(2^m,i);
    if IsAbelian(g) then continue; fi;
    stats[1]:=stats[1]+1;
    w:=Reversed(SortedList(AbelianInvariants(g))); c:=AbelianInvariants(Centre(g));
    key:=String([w,c]);
    if not IsBound(profiles.(key)) then profiles.(key):=P7Cheap(m,w,c); fi;
    ep:=fail; cd:=fail; fr:=fail;
    for row in profiles.(key) do
      stats[2]:=stats[2]+1; z:=row[1];
      if row[2]="Webb" then stats[3]:=stats[3]+1; continue; fi;
      if row[2]="tie" then stats[4]:=stats[4]+1; continue; fi;
      if row[2]="Phi" then
        if fr=fail then fr:=Exponent(Intersection(Centre(g),FrattiniSubgroup(g))); fi;
        if fr<z[1] then stats[5]:=stats[5]+1; continue; fi;
      fi;
      if ep=fail then
        q:=IsomorphismPcpGroup(g);
        ep:=SchurExtensionEpimorphism(Image(q));
        kiso:=IsomorphismPcGroup(TorsionSubgroup(Kernel(ep)));
        mi:=AbelianInvariants(Image(kiso));
      fi;
      if Maximum(Concatenation([1],mi))<Maximum(c) then stats[6]:=stats[6]+1; continue; fi;
      if not IsBound(a[i]) then a[i]:=Size(AutomorphismGroup(g)); fi;
      if a[i]<=0 then Error("unknown census entry"); fi;
      s:=a[i]*AutZSize(z); raw:=HomCount(mi,z);
      if s>=1024*raw then stats[7]:=stats[7]+1; continue; fi;
      if cd=fail then cd:=P7Rows(q,ep,kiso); fi;
      r:=GoodCount(cd,z);
      if s>1024*r then stats[8]:=stats[8]+1; continue; fi;
      stats[9]:=stats[9]+1;
      Print("KEEP ",[m,i,z,w,c,mi,a[i],s,raw,r],"\n");
    od;
  od;
  Print("DONE ",[m,lo,hi,stats,Runtime()],"\n");
end;;
P7M:=P7Env("P7_M",0);;
if P7M=0 then
  for m in [3..7] do P7Scan(m,1,NrSmallGroups(2^m)); od;
elif P7M=9 then
  P7Scan(9,P7Env("P7_LO",1),P7Env("P7_HI",60903));
else
  P7Scan(P7M,P7Env("P7_LO",1),P7Env("P7_HI",NrSmallGroups(2^P7M)));
fi;
QUIT;
