# Run from the g16 directory; optional P6_LO, P6_HI restrict the order-256 part.
SizeScreen([200,50]);;
LoadPackage("polycyclic");;
P6Orders:=function(n)
  local d,file,a,f,line,b,i;
  d:=Directory("../../search/out");
  a:=[];
  for file in DirectoryContents(d) do
    if not StartsWith(file,Concatenation("ag_",String(n),"_")) or not EndsWith(file,".txt") then continue; fi;
    f:=InputTextFile(Filename(d,file));
    while not IsEndOfStream(f) do
      line:=ReadLine(f);
      if line=fail then break; fi;
      b:=SplitString(line," \n\r");
      i:=Int(b[2]);
      if Int(b[1])<>n or IsBound(a[i]) then Error("bad census row"); fi;
      a[i]:=Int(b[4]);
    od;
    CloseStream(f);
  od;
  if not IsDenseList(a) or Length(a)<>NrSmallGroups(n) then Error("census incomplete"); fi;
  return a;
end;;

# Dimensions of 2^(j-1)D/2^j D, used for embedding, exponent and Hom order.
P6Layers:=inv->List([1..8],j->Number(inv,x->x>=2^j));;
P6Zs:=[];
for n in [4,8,16,32,64] do
  for i in [1..NrSmallGroups(n)] do
    g:=SmallGroup(n,i);
    if IsAbelian(g) and Exponent(g)>2 then
      Add(P6Zs,[n,Exponent(g),P6Layers(AbelianInvariants(g)),Size(AutomorphismGroup(g))]);
    fi;
  od;
od;
Print("central types=",Length(P6Zs),"\n");

P6Profile:=function(n,w,c)
  local profiles,s,w0,w1,cl,z,l,h,h0,a;
  profiles:=[]; s:=Product(c); w0:=P6Layers(w); cl:=P6Layers(c);
  for z in P6Zs do
    if z[3][1]=1 and w0[2]=0 then continue; fi;
    w1:=List([1..8],j->Maximum(w0[j],Minimum(1,z[3][j])));
    h0:=2^(w1*z[3]);
    if h0*n>512*s then continue; fi;
    l:=List([1..8],j->w0[j]*z[3][j]);
    if ForAny([1..8],j->cl[j]>l[j]) then continue; fi;
    h:=2^Sum(l);
    if h>=s*z[1] then continue; fi;
    a:="pass";
    if n=256 then
      if Maximum(w)<z[2] then a:="N1";
      elif h=s then
        if l<>cl or Maximum(c)<z[2] then Error("equal order embedding inconsistent"); fi;
      elif h=2*s then
        if Maximum(c)<z[2] then a:="N2-exponent"; else a:="Frattini"; fi;
      else Error("unexpected index"); fi;
    fi;
    Add(profiles,[z,a]);
  od;
  return profiles;
end;;

P6VerifyRange:=function(n,first,last)
  local aut,profiles,stats,i,g,c,w,b,key,row,z,gate,mult,raw,q,ep,fr,rawsurv,abc;
  aut:=P6Orders(n); profiles:=rec(); stats:=[0,0,0,0,0,0,0]; rawsurv:=[];
  for i in [first..last] do
    if i mod 3000=0 then Print("reached ",i," ",stats,"\n"); fi;
    g:=SmallGroup(n,i);
    if IsAbelian(g) then continue; fi;
    stats[1]:=stats[1]+1;
    w:=AbelianInvariants(g);
    c:=AbelianInvariants(Center(g));
    key:=String([w,c]);
    if not IsBound(profiles.(key)) then profiles.(key):=P6Profile(n,w,c); fi;
    mult:=fail; fr:=fail;
    for row in profiles.(key) do
      stats[2]:=stats[2]+1;
      z:=row[1]; gate:=row[2];
      if gate="N1" then stats[3]:=stats[3]+1; continue; fi;
      if gate="N2-exponent" then stats[4]:=stats[4]+1; continue; fi;
      if gate="Frattini" then
        if fr=fail then
          # A central element belongs to Phi iff its image in the abelianization is a square.
          abc:=NaturalHomomorphismByNormalSubgroup(g,DerivedSubgroup(g));
          b:=Set(AsList(Image(abc)),x->x^2);
          fr:=Maximum(List(Filtered(AsList(Center(g)),x->Image(abc,x) in b),Order));
        fi;
        if fr<z[2] then stats[5]:=stats[5]+1; continue; fi;
      fi;
      if mult=fail then
        q:=Image(IsomorphismPcpGroup(g));
        ep:=SchurExtensionEpimorphism(q);
        mult:=AbelianInvariants(Image(IsomorphismPcGroup(TorsionSubgroup(Kernel(ep)))));
      fi;
      if Maximum(Concatenation([1],mult))<Maximum(c) then stats[6]:=stats[6]+1; continue; fi;
      if aut[i]<=0 then Error("no automorphism order"); fi;
      raw:=2^(P6Layers(mult)*z[3]);
      if aut[i]*z[4]>=512*raw then stats[7]:=stats[7]+1; continue; fi;
      Add(rawsurv,[i,z[1],z[2],raw,aut[i]]);
    od;
  od;
  Print("RANGE ",n," ",first,"..",last," stats=",stats," rawsurv=",rawsurv,"\n");
end;;

lo:=333;; hi:=28046;;
if IsBound(GAPInfo.SystemEnvironment.P6_LO) then lo:=Int(GAPInfo.SystemEnvironment.P6_LO); fi;
if IsBound(GAPInfo.SystemEnvironment.P6_HI) then hi:=Int(GAPInfo.SystemEnvironment.P6_HI); fi;
if lo=333 then P6VerifyRange(128,1091,2328); fi;
P6VerifyRange(256,lo,hi);
Print("P6 independent census DONE\n");
QUIT;
