SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("lean/L3/yes_leaf_O6/cand_10.g");;
MarkScreen:=function()
  local da,p,s,q,z,eta,v,k,c,a,b,g,m,n,ms,ns,i,lines,tables,seen,r,h;
  da:=O6Mark11(); p:=da[1]; s:=ClosureGroup(Centre(da[2]),Centre(da[3]));
  q:=p/s; z:=Centre(q); eta:=NaturalHomomorphismByNormalSubgroup(q,z); v:=Image(eta);
  Assert(0,Size(z)=32 and IsElementaryAbelian(z) and IsElementaryAbelian(v));
  for i in [2,3,4] do
    c:=Filtered(AllSubgroups(v),u->Size(u)=2^i);
    Print("ambient dimension ",i," : [derived, Frattini, /centre, cyclic 4 power direction, id if small] ",
      Collected(List(c,function(u)
        local x,id;
        x:=PreImage(eta,u); id:=0;
        if Size(x)<=256 then id:=IdGroup(x)[2];fi;
        return [Size(DerivedSubgroup(x)),Size(FrattiniSubgroup(x)),Index(x,Centre(x)),not IsSubset(DerivedSubgroup(q),FrattiniSubgroup(x)),id];
      end)),"\n");
  od;
  ms:=[]; ns:=[];
  for h in Filtered(NormalSubgroups(q),u->Index(q,u)=4) do
    if IsCyclic(q/h) then Add(ms,h);else Add(ns,h);fi;
  od;
  Print("all M [id, Phi(M)=Q', projection, centre index] ",
    Collected(List(ms,h->[IdGroup(h)[2],FrattiniSubgroup(h)=DerivedSubgroup(q),Size(Image(eta,h)),Index(h,Centre(h))])),"\n");
  tables:=[];
  for m in ms do for n in ns do
    if Size(ClosureGroup(m,n))<>Size(q) then continue;fi;
    r:=Intersection(m,n);
    Add(tables,[IdGroup(n)[2],Size(Image(eta,n)),Size(Image(eta,r)),Size(FrattiniSubgroup(n)),Index(n,Centre(n)),Size(DerivedSubgroup(n)),IsElementaryAbelian(r)]);
  od;od;
  Print("all generating pairs [N id, proj N, proj D, Phi(N), index centre N, derived N, elementary D] ",Collected(tables),"\n");
end;;
MarkScreen();
QUIT;
