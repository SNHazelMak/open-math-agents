# Run from g21, with the neighbouring research directories in place.
Read("../screenlib.g");;
Read("../g15/P4_core.g");;
ScreenSelfTest();
LoadPackage("polycyclic");;
SizeScreen([500,100]);;
LtcOrders:=function(n)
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
        if r[3]="cyc" then
          if not IsCyclic(SmallGroup(n,i)) then Error("cyclic"); fi;
          a[i]:=n/2;
        fi;
        if a[i]<=0 then Error("unknown order"); fi;
      od;
      CloseStream(f);
    fi;
  od;
  if Length(a)<>NrSmallGroups(n) or not IsDenseList(a) then Error("census incomplete"); fi;
  return a;
end;;
LtcReport:=function(g,i)
  local a,z,hom,gains;
  a:=Size(AutomorphismGroup(g));
  if 2^LogInt(a,2)<>a then return; fi;
  z:=AbelianInvariants(Centre(g));
  hom:=List([[2],[4],[2,2]],t->HomCount(t,z));
  gains:=hom*a/Size(g);
  if Minimum(gains)<=2 then
    Print("HIT ",[Size(g),i,z,a,gains],"\n");
  fi;
end;;
LtcFilter:=function(m,lo,hi)
  local n,a,i,g,z,t,w,c,h,bound,stats,ep,mi,q,kiso,raw,s;
  n:=2^m; a:=LtcOrders(n); stats:=[0,0,0,0];
  for i in [lo..hi] do
    if i mod 2000=0 then Print("AT ",m," ",i," ",stats," ",Runtime(),"\n"); fi;
    if 2^LogInt(a[i],2)=a[i] and a[i]<=n then LtcReport(SmallGroup(n,i),i); fi;
    g:=SmallGroup(n,i);
    if IsCyclic(g) then continue; fi;
    c:=AbelianInvariants(Centre(g)); w:=AbelianInvariants(g);
    mi:=fail;
    for t in Partitions(9-m) do
      stats[1]:=stats[1]+1; z:=List(t,x->2^x); bound:=1024/2^Length(z);
      h:=Concatenation(List(w,x->List(z,y->Gcd(x,y))));
      if n*Product(h)>bound*Product(c) or not Embeds(c,h) then continue; fi;
      stats[2]:=stats[2]+1;
      if mi=fail then
        q:=IsomorphismPcpGroup(g);
        ep:=SchurExtensionEpimorphism(Image(q));
        kiso:=IsomorphismPcGroup(TorsionSubgroup(Kernel(ep)));
        mi:=AbelianInvariants(Image(kiso));
      fi;
      if Maximum(Concatenation([1],mi))<Maximum(c) then continue; fi;
      s:=a[i]*AutZSize(z); raw:=HomCount(mi,z);
      if s>=bound*raw then continue; fi;
      stats[3]:=stats[3]+1;
      Print("KEEP ",[m,i,z,w,c,mi,a[i],raw],"\n");
    od;
  od;
  Print("DONE ",m," ",stats," ",Runtime(),"\n");
end;;
if IsBound(GAPInfo.SystemEnvironment.LTC_LO) then
  lo:=Int(GAPInfo.SystemEnvironment.LTC_LO);; hi:=Int(GAPInfo.SystemEnvironment.LTC_HI);;
  Print("RANGE ",[lo,hi],"\n");
  LtcFilter(8,lo,hi);
else
  LtcReport(TrivialGroup(),1);
  LtcReport(CyclicGroup(512),1);
  for m in [1..8] do LtcFilter(m,1,NrSmallGroups(2^m)); od;
fi;
QUIT;
