SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
LineCountsR4:=function(i)
  local p,ab,a,ms,ns,m,n,d,gs,r,t,flags,fails,u,c,g;
  p:=SmallGroup(64,i);
  ab:=NaturalHomomorphismByNormalSubgroup(p,DerivedSubgroup(p)); a:=Image(ab);
  ms:=Set(List(GQuotients(a,CyclicGroup(4)),x->PreImage(ab,Kernel(x))));
  ns:=Set(List(GQuotients(a,ElementaryAbelianGroup(4)),x->PreImage(ab,Kernel(x))));
  fails:=[];
  for n in ns do
    gs:=Filtered(MaximalSubgroups(p),x->IsSubgroup(x,n));
    for m in ms do
      d:=Intersection(m,n);
      if Index(p,d)<>16 then continue; fi;
      r:=ClosureGroup(DerivedSubgroup(m),DerivedSubgroup(n));
      if Exponent(r)>2 or not IsSubgroup(Centre(p),r) then continue; fi;
      t:=First(AsList(n),x->not x^2 in d and IsOne(x^4));
      if t=fail then continue; fi;
      flags:=[];
      for g in gs do
        u:=First(AsList(Intersection(m,g)),x->not x in d); c:=Comm(u,t);
        Add(flags,Agemo(g,2,2)<>Group(c^2));
      od;
      Add(fails,Number(flags,x->x));
    od;
  od;
  Print([64,i],": failures per pair ",Collected(fails)," total lines ",Sum(fails),"\n");
end;;
for iR4 in [83..86] do LineCountsR4(iR4); od;
FourthR4:=function()
  local p,g,d,m,n,gs,v,phi,fibers;
  p:=AbelianGroup([8,4,2,2]); g:=GeneratorsOfGroup(p); d:=Group(g[1]);
  m:=Group(g[1],g[3],g[4]); n:=Group(g[1],g[2]);
  gs:=List([g[3],g[4],g[3]*g[4]],v->ClosureGroup(n,v));
  phi:=Set(List(AsList(d),x->x^4));
  if Length(phi)<>2 or Intersection(m,n)<>d or Set(List(AsList(m),x->x^4))<>phi then Error("axes"); fi;
  for v in gs do
    fibers:=Collected(List(AsList(v),x->x^4));
    if Set(List(fibers,x->x[1]))<>phi or Set(List(fibers,x->x[2]))<>[32] then Error("fibers"); fi;
  od;
  Print("Nontrivial fourth-value control ",IdGroup(p)," two fibers of size 32 per line\n");
end;;
FourthR4();
QUIT;
