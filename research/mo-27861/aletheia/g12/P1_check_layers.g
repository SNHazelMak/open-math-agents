# Run after P1_check.g in g12; shares the census reader only.
SizeScreen([220,100]);;
Print("GAP ",GAPInfo.Version,"\n");
src:=StringFile("P1_check.g");;
ReadAsFunction(InputTextString(Concatenation(src{[PositionSublist(src,"P1Census:=")..PositionSublist(src,"P1Graph:=")-1]},"return;")))();
P1Layers:=function(g,p,s,stats,show)
  local n,a,c,f,b,j,z,d,r,u,t,h,v,ell,m,lower,q,w,H;
  n:=Size(g);
  if IsAbelian(g) then return; fi;
  z:=Centre(g);
  if Exponent(z)<>p then return; fi;
  if s=fail then a:=AutomorphismGroup(g); s:=Size(a); fi;
  stats[1]:=stats[1]+1;
  c:=NilpotencyClassOfGroup(g);
  f:=FrattiniSubgroup(g);
  d:=LogInt(Index(g,f),p);
  r:=LogInt(Size(z),p);
  if s=p^LogInt(s,p) then
    stats[2]:=stats[2]+1;
    if n<=64 or p<>2 or s<=n or show then
      if not IsBound(a) then a:=AutomorphismGroup(g); fi;
      H:=Image(IsomorphismPcGroup(a));
      if Exponent(Centre(H))<>p then Error("centre exponent"); fi;
      if s=n and not (p=2 and n=8 and IdGroup(g)=[8,3]) and Size(Centre(H))<p^(d*r) then Error("centre growth"); fi;
      stats[3]:=stats[3]+1;
    fi;
  fi;
  if c<=4 and s mod n<>0 then Error("divisibility"); fi;
  if r=1 then return; fi;
  if not IsSubgroup(f,z) then
    stats[4]:=stats[4]+1;
    if s mod (p*n)<>0 then Error("split"); fi;
    return;
  fi;
  b:=Reversed(UpperCentralSeries(g))[3];
  u:=LogInt(Index(b,z),p);
  t:=r*d-u;
  if t<0 or s mod (p^t*Index(g,z))<>0 then Error("central bound"); fi;
  if t>=r then return; fi;
  stats[5]:=stats[5]+1;
  if not IsSubgroup(f,b) or Centralizer(g,b)<>f then Error("rigidity"); fi;
  j:=Reversed(UpperCentralSeries(g))[4];
  q:=NaturalHomomorphismByNormalSubgroup(g,b);
  w:=Image(q,f);
  h:=LogInt(Index(w,ClosureGroup(FrattiniSubgroup(w),CommutatorSubgroup(w,Image(q)))),p);
  v:=LogInt(Index(Intersection(j,f),b),p);
  ell:=LogInt(Index(f,z),p);
  m:=(d-1)*u-r*Binomial(d,2)+r*h-v;
  lower:=Maximum(t,m);
  if s mod (Index(g,z)*p^lower)<>0 then Error("shift bound"); fi;
  if c<=4 and v<>h then Error("layers"); fi;
  if c=3 then stats[6]:=stats[6]+1; elif c=4 then stats[7]:=stats[7]+1; else stats[8]:=stats[8]+1; fi;
  if show then
    Print("test [n,c,d,r,u,t,h,v,m,|Out|,pAut]= ",[n,c,d,r,u,t,h,v,m,s/Index(g,z),s=p^LogInt(s,p)],"\n");
  fi;
end;;
P1Run:=function(p,e)
  local n,j,l,s,i,g,stats;
  for j in [3..e] do
    n:=p^j;
    if p=2 then l:=P1Census(n); fi;
    stats:=List([1..8],x->0);
    for i in [1..NrSmallGroups(n)] do
      if p=2 then s:=l[i]; else s:=fail; fi;
      g:=SmallGroup(n,i);
      P1Layers(g,p,s,stats,false);
    od;
    Print("n=",n," stats=",stats,"\n");
  od;
end;;
P1Example:=function(p)
  local col,g;
  # x, y, c, a, b, x^p, y^p, c^p, z. [y,x]=c.
  col:=FromTheLeftCollector(9);
  for g in [1..9] do SetRelativeOrder(col,g,p); od;
  SetPower(col,1,[6,1]); SetPower(col,2,[7,1]); SetPower(col,3,[8,1]);
  SetConjugate(col,2,1,[2,1,3,1]);
  SetConjugate(col,3,1,[3,1,4,1]); SetConjugate(col,3,2,[3,1,5,1]);
  SetConjugate(col,4,1,[4,1,8,1]); SetConjugate(col,4,2,[4,1,9,1]);
  SetConjugate(col,5,1,[5,1,9,1]); SetConjugate(col,5,2,[5,1,8,1]);
  if p=3 then
    SetConjugate(col,6,2,[6,1,8,1]); SetConjugate(col,7,1,[7,1,8,2]);
  else
    SetConjugate(col,6,2,[6,1,8,p-1]); SetConjugate(col,7,1,[7,1,8,1]);
  fi;
  UpdatePolycyclicCollector(col);
  if not IsConfluent(col) then Error("presentation"); fi;
  g:=PcpGroupByCollector(col);
  return Image(IsomorphismPcGroup(g));
end;;
Print("stats: nonabelian elemZ, pAut, image centre checked, split rank>=2, tight(t<r) rank>=2 nonsplit, tight c=3,c=4,c>=5\n");
teststats:=List([1..8],x->0);;
P1Layers(P1Example(3),3,fail,teststats,true);
if teststats[7]<>1 then Error("expected tight class four"); fi;
P1Run(5,4);
P1Run(3,6);
P1Run(2,8);
Print("DONE\n");
QUIT;
