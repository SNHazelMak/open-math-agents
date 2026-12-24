CheckIsolation:=function()
 local row,p,m,n,d,g,x,t,y,v,c,e,iso,arr;
 row:=IsolationControl(); p:=row[1];m:=row[2];n:=row[3];d:=row[4];
 g:=Pcgs(p);x:=g[1];t:=g[2];y:=g[3];v:=g{[6..17]};
 Assert(0,Size(p)=2^17 and Size(m)=2^15 and Size(n)=2^15);
 Assert(0,IsNormal(p,m) and IsNormal(p,n) and Intersection(m,n)=d and ClosureGroup(m,n)=p);
 Assert(0,AbelianInvariants(p/m)=[4] and AbelianInvariants(p/n)=[2,2]);
 c:=List([x,y,x*y],w->ClosureGroup(d,t*w));
 e:=List([x,y,x*y],w->ClosureGroup(n,w));
 Assert(0,ForAll(c,j->IsNormal(p,j) and Intersection(m,j)=d and AbelianInvariants(p/j)=[2,2]));
 iso:=function(h,k,s,r,perm)
  local img,map;
  img:=Concatenation(List(perm,i->v{[3*i-2..3*i]}));
  map:=GroupHomomorphismByImages(h,k,Concatenation(s,v),Concatenation(r,img));
  return map<>fail and IsBijective(map);
 end;
 Assert(0,iso(m,n,[x,y],[t,x^2],[2,4,3,1]));
 Assert(0,iso(m,c[1],[x,y],[(x*t)^3*x^2,x^2],[3,4,2,1]));
 Assert(0,iso(e[1],e[3],[x,t],[x*y*t^3,t],[1,2,4,3]));
 arr:=Concatenation([m,n],c,e);
 Print("order ",Size(p)," rank ",Length(AbelianInvariants(p))," checked M->N, M->Cx, Gx->Gxy",
   " derived orders ",List(arr,i->Size(DerivedSubgroup(i))),
   " B orders ",List(arr,i->Size(FBS(i))),"\n");
 Assert(0,ForAll(c{[2,3]},j->Size(DerivedSubgroup(j))<>Size(DerivedSubgroup(m))));
end;;
CheckIsolation();
