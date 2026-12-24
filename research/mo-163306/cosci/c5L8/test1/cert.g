CheckFrame:=function(row)
 local p,m,n,d,g,h,q,z,c;
 p:=row[1];m:=row[2];n:=row[3];d:=row[4];g:=Pcgs(p);
 Assert(0,Size(p)=8192 and Size(m)=2048 and Size(n)=2048 and Size(d)=512);
 Assert(0,IsNormal(p,m) and IsNormal(p,n) and Intersection(m,n)=d and ClosureGroup(m,n)=p);
 Assert(0,AbelianInvariants(p/m)=[4] and AbelianInvariants(p/n)=[2,2]);
 h:=GroupHomomorphismByImages(m,n,g{[2,3,5,6,7,8,9,10,11,12,13]},g{[1,5,4,12,13,10,6,7,8,9,11]});
 Assert(0,h<>fail and IsBijective(h));
 q:=FData(p,m,n);
 for c in q.C do
  Assert(0,IsNormal(p,c) and Intersection(m,c)=d and AbelianInvariants(p/c)=[2,2]);
 od;
 z:=Concatenation([m,n],q.C,q.G);
 Print("size ",Size(p)," rank ",Length(AbelianInvariants(p))," kernel iso ",IsBijective(h),
   " derived orders ",List(z,x->Size(DerivedSubgroup(x)))," involutions+1 ",List(z,FInv),
   " B orders ",List(z,x->Size(FBS(x))),"\n");
 Assert(0,ForAll(q.C,c->Size(DerivedSubgroup(c))<>Size(DerivedSubgroup(m))));
end;;
