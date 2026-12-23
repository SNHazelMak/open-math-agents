# Auxiliary incoming-edge bound: cyclic centre, |P| >=1024.
src:=StringFile("Ltc2_check.g");;
Read(InputTextString(src{[1..PositionSublist(src,"LtcReport:=")-1]}));
LtcCyclic:=function(m,lo,hi,bound)
  local a,i,g,w,c,mx,mi,q,ep,ki,j,z,s,raw,h,stats;
  a:=LtcOrders(2^m); stats:=[0,0,0,0];
  Print("RANGE ",[m,lo,hi,bound],"\n");
  for i in [lo..hi] do
    if i mod 2000=0 then Print("AT ",m," ",i," ",stats," ",Runtime(),"\n"); fi;
    g:=SmallGroup(2^m,i);
    if IsAbelian(g) then continue; fi;
    stats[1]:=stats[1]+1;
    w:=AbelianInvariants(g); c:=AbelianInvariants(Centre(g));
    if 2^m*HomCount(w,[2^(10-m)])>bound*Product(c) or not Embeds(c,w) then continue; fi;
    stats[2]:=stats[2]+1;
    q:=IsomorphismPcpGroup(g);
    ep:=SchurExtensionEpimorphism(Image(q));
    ki:=IsomorphismPcGroup(TorsionSubgroup(Kernel(ep)));
    mi:=AbelianInvariants(Image(ki));
    if Maximum(Concatenation([1],mi))<Maximum(c) then continue; fi;
    mx:=LogInt(bound*Product(mi),2)-LogInt(a[i],2)+1;
    for j in [10-m..mx] do
      z:=[2^j];
      h:=List(w,x->Gcd(x,z[1]));
      if 2^m*Product(h)>bound*Product(c) or not Embeds(c,h) then continue; fi;
      if m=8 and Maximum(w)<z[1] and Maximum(mi)<z[1] then continue; fi;
      stats[3]:=stats[3]+1;
      s:=a[i]*2^(j-1); raw:=HomCount(mi,z);
      if s>=bound*raw then continue; fi;
      stats[4]:=stats[4]+1;
      Print("KEEP ",[m,i,z,w,c,mi,a[i],raw],"\n");
    od;
  od;
  Print("DONE ",m," ",stats," ",Runtime(),"\n");
end;;
if IsBound(GAPInfo.SystemEnvironment.LTC_LO) then
  LtcCyclic(8,Int(GAPInfo.SystemEnvironment.LTC_LO),Int(GAPInfo.SystemEnvironment.LTC_HI),512);
elif IsBound(GAPInfo.SystemEnvironment.LTC_BIG) then
  for m in [3..7] do LtcCyclic(m,1,NrSmallGroups(2^m),512); od;
else
  for m in [3..7] do LtcCyclic(m,1,NrSmallGroups(2^m),256); od;
fi;
QUIT;
