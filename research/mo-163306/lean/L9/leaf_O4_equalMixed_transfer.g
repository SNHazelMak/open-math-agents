SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
em9T:=g->Subgroup(g,Filtered(AsList(g),a->Order(a)=2));;
em9K:=a->Omega(Centre(a),2,1);;
em9Max:=function(g)
 local e,m;
 e:=Filtered(List(ConjugacyClassesSubgroups(g),Representative),IsElementaryAbelian);
 m:=Maximum(List(e,Size));
 return [m,Filtered(e,h->Size(h)=m)];
end;;
em9Transfer:=function(g,c)
 local z,ys,D,A,B,D1,y,k,k1,j,a,b,Y,alpha,n,d,t,mg,md,nh,x;
 z:=Centre(g);
 ys:=Filtered(AsList(g),y->Order(y)=2 and Index(g,Centralizer(g,y))=4 and
      ForAll(GeneratorsOfGroup(g),h->Comm(y,h) in z));
 if ys=[] then return;fi;
 mg:=fail;
 for D in NormalSubgroups(g) do
  if Index(g,D)<>4 or not IsCyclic(g/D) then continue;fi;
  A:=em9T(D); k:=em9K(A); md:=fail;
  for y in ys do
   D1:=Centralizer(g,y); B:=em9T(D1); k1:=em9K(B);
   if Size(A)<>Size(B) or Size(k)<>Size(k1) then continue;fi;
   c[1]:=c[1]+1;
   Assert(0,(y in k)=(A=B));
   if y in D then
     Assert(0,IsSubgroup(D,k1) and IsSubgroup(D1,k));
     if not y in k then c[2]:=c[2]+1;fi;
     continue;
   fi;
   c[3]:=c[3]+1;
   j:=Intersection(A,B);
   x:=First(AsList(k),a->not a in j);
   Assert(0,x<>fail and Index(A,j)=2 and Index(B,j)=2);
   alpha:=Comm(x,y); Y:=Group(List(GeneratorsOfGroup(g),h->Comm(y,h)));
   Assert(0,Order(alpha)=2 and Size(Y)=4 and Centralizer(A,y)=j);
   if md=fail then md:=em9Max(D);fi;
   if mg=fail then mg:=em9Max(g);fi;
   for t in md[2] do
     Assert(0,IsSubgroup(t,k) and Index(t,Intersection(t,D1))=2);
   od;
   if mg[1]=md[1] then c[4]:=c[4]+1;fi;
   if mg[1]=2*md[1] then
     c[5]:=c[5]+1;
     for t in mg[2] do
       Assert(0,IsSubgroup(t,k) and Index(t,Intersection(t,D1))=4);
     od;
   fi;
   for n in AsList(Centralizer(g,k)) do
     if n in D or Order(n)<>2 then continue;fi;
     d:=n*y;
     Assert(0,d in D and d^2=Comm(y,d) and d^2 in Y and not d^2 in Group(alpha));
     Assert(0,Comm(x,d)=alpha and (x*d)^2=alpha*d^2 and IsSubgroup(FrattiniSubgroup(D),Y));
     c[6]:=c[6]+1;
   od;
  od;
 od;
end;;
em9tc:=List([1..6],i->0);; em9start:=Runtime();;
for em9n in [16,32,64,128] do
 for em9i in [1..NrSmallGroups(em9n)] do
   if em9n=128 and em9i mod 5<>0 then continue;fi;
   if Runtime()-em9start>140000 then break;fi;
   em9Transfer(SmallGroup(em9n,em9i),em9tc);
 od;
 Print("through ",em9n," (last ID ",em9i,"): ",em9tc,"\n");
od;
QUIT;
