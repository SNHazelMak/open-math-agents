# No source-order bound: rank >=2 centre and twisted order <=1024.
src:=StringFile("Ltc2_check.g");;
Read(InputTextString(src{[1..PositionSublist(src,"LtcReport:=")-1]}));
LtcLarge:=function(m)
  local a,i,g,w,c,k,mx,mi,q,ep,ki,b,j,z,s,raw,h,stats;
  a:=LtcOrders(2^m); stats:=[0,0,0,0];
  for i in [1..Length(a)] do
    g:=SmallGroup(2^m,i);
    if IsAbelian(g) then continue; fi;
    stats[1]:=stats[1]+1;
    w:=AbelianInvariants(g); c:=AbelianInvariants(Centre(g));
    if 2^m*4^Length(w)>256*Product(c) then continue; fi;
    stats[2]:=stats[2]+1;
    q:=IsomorphismPcpGroup(g);
    ep:=SchurExtensionEpimorphism(Image(q));
    ki:=IsomorphismPcGroup(TorsionSubgroup(Kernel(ep)));
    mi:=AbelianInvariants(Image(ki));
    if Maximum(Concatenation([1],mi))<Maximum(c) then continue; fi;
    mx:=LogInt(256*Product(mi)^2,2)-LogInt(a[i],2)+2;
    for b in [1..QuoInt(mx,4)] do
      for j in [Maximum(b,10-m-b)..mx-3*b] do
        z:=[2^j,2^b];
        h:=Concatenation(List(w,x->List(z,y->Gcd(x,y))));
        if 2^m*Product(h)>256*Product(c) or not Embeds(c,h) then continue; fi;
        stats[3]:=stats[3]+1;
        s:=a[i]*AutZSize(z); raw:=HomCount(mi,z);
        if s>=256*raw then continue; fi;
        stats[4]:=stats[4]+1;
        Print("KEEP ",[m,i,z,w,c,mi,a[i],raw],"\n");
      od;
    od;
  od;
  Print("DONE ",m," ",stats," ",Runtime(),"\n");
end;;
for m in [3..7] do LtcLarge(m); od;
QUIT;
