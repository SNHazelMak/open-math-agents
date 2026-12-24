SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
TT:=function()
 local f,v,g,cla,cl,h,orb,trans,r,dd,a,b,j,k,t,n,aligned;
 f:=GF(2); v:=Filtered(AsList(f^3),x->not IsZero(x));
 g:=GL(3,2); cla:=ConjugacyClassesSubgroups(g); n:=0; aligned:=0;
 for cl in cla do
  h:=Representative(cl);
  orb:=Orbits(h,v,OnRight);
  trans:=List(orb,a->Filtered(v,b->ForAny(a,x->IsZero(x*b) and IdentityMat(3,f)+List(b,y->y*x) in h)));
  for j in [1..Length(orb)] do for k in [1..Length(orb)] do
   if j<>k and Length(trans[j])>0 and Length(trans[k])>0 then
    n:=n+1;
    Assert(0,ForAll(trans[j],a->ForAll(orb[k],b->IsZero(a*b))) or ForAll(trans[k],a->ForAll(orb[j],b->IsZero(a*b))));
    if Length(trans[j])>=3 then aligned:=aligned+1; fi;
   fi;
  od; od;
 od;
 Print("GL3 ",Length(cla)," pairs ",n," dense ",aligned,"\n");
end;;
WW:=function()
 local p,nn,a,n,b,g,i,j,ww,x,y,ys,pp,q,r,z,l,old,ev,dlt,s,words,its,test,matches,orig,f;
 words:=[function(x,y) return x^2; end,function(x,y) return x^4; end,function(x,y) return Comm(x,y); end,function(x,y) return Comm(Comm(x,y),x); end,function(x,y) return Comm(x,y)^2; end,function(x,y) return x^2*Comm(x,y); end];;
 its:=0; test:=0; matches:=0;
 for i in [1..NumberSmallGroups(32)] do
  p:=SmallGroup(32,i); nn:=NormalSubgroups(p);
  for n in Filtered(nn,r->Index(p,r)=4 and IsElementaryAbelian(p/r) and not IsAbelian(r)) do
   a:=First(nn,r->IsAbelian(r) and Size(ClosureGroup(n,r))=32); if a=fail then continue; fi;
   b:=First(AsList(a),r->not r in n); g:=ClosureGroup(n,b); its:=its+1;
   l:=Intersection(a,n);
   orig:=List(words,w->Subgroup(n,Set(Cartesian(AsList(n),AsList(n)),xy->w(xy[1],xy[2]))));
   dlt:=List(words,w->Subgroup(a,Set(Cartesian(AsList(n),AsList(n)),xy->w(xy[1],xy[2])^-1*w(xy[1]*b,xy[2]))));
   for j in [1..Length(words)] do
    f:=words[j]; dlt[j]:=ClosureGroup(dlt[j],Subgroup(a,Set(Cartesian(AsList(n),AsList(n)),xy->f(xy[1],xy[2])^-1*f(xy[1],xy[2]*b))));
    Assert(0,ClosureGroup(orig[j],dlt[j])=Subgroup(g,Set(Cartesian(AsList(g),AsList(g)),xy->f(xy[1],xy[2]))));
   od;
   repeat
    old:=l; s:=TrivialSubgroup(n);
    for j in [1..Length(words)] do if IsSubset(l,dlt[j]) then s:=ClosureGroup(s,orig[j]); fi; od;
    l:=Intersection(a,s); test:=test+1;
   until old=l;
   if Size(s)>1 then matches:=matches+1; fi;
  od;
 od;
 Print("word sample ",its," iterations ",test," positive fixed ",matches,"\n");
end;;
TT(); WW();
QUIT;
