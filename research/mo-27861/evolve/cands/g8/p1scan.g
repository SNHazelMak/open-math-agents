LoadPackage("autpgrp");;
Print(GAPInfo.Version," ",IsBound(AutomorphismGroupPGroup)," ",Runtime(),"\n");
p1test := function(i)
  local g,a,b,s,y,q,v,h,t,z,j,r,p,n,k;
  g:=SmallGroup(729,i);
  if RankPGroup(g)<>2 then return; fi;
  a:=AutomorphismGroupPGroup(g);
  if Size(a) mod 2<>0 then return; fi;
  b:=IsomorphismPermGroup(a);
  p:=Image(b);
  s:=SylowSubgroup(p,2);
  for y in List(ConjugacyClasses(s),Representative) do
    if Order(y)<>2 then continue; fi;
    v:=PreImagesRepresentative(b,y);
    z:=Number(Elements(Centre(g)),x->Image(v,x)=x);
    if z=1 then continue; fi;
    k:=Number(Elements(g),x->Image(v,x)=x);
    n:=Size(Centralizer(p,y));
    if n>4*k then continue; fi;
    h:=SemidirectProduct(Group(v),g);
    t:=Image(IsomorphismPcGroup(h));
    Print("H ",i," ",Size(a)," Z=",z," r=",n/(2*k)," ",IdGroup(t)," ",Runtime(),"\n");
  od;
end;;
for i in [1..100] do
  p1test(i);
  if i mod 10=0 then Print("at ",i," ",Runtime(),"\n"); fi;
od;
QUIT;
