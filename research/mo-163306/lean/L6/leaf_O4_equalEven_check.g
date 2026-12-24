# Run in research/mo-163306. Local controls: interpretation of the kernel signatures;
# action of an order-four element on a normal abelian subgroup.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("cosci/c4/test1/lib.g");;
E6CD:=function(G,counts)
 local data,cd,pairs,a,b,x,e,y,f,disp,step;
 data:=Polar4(G);cd:=CD4(data,G);
 pairs:=[];
 for a in cd.mem do
  x:=Sub4(data,a);e:=Centralizer(G,x);
  if IsSubgroup(x,e) then Add(pairs,[x,e]);fi;
 od;
 for a in pairs do for b in pairs do
  x:=a[1];e:=a[2];y:=b[1];f:=b[2];
  if Size(x)<>Size(y) or x=y then continue;fi;
  disp:=Index(x,Intersection(x,y));step:=Index(f,Intersection(x,f));
  if disp<>Index(e,Intersection(e,f)) or step<>Index(e,Intersection(y,e)) or
     Index(x,e)<(disp/step)^2 then Error("displacement");fi;
  counts[1]:=counts[1]+1;
  if disp>step then counts[2]:=counts[2]+1;fi;
 od;od;
end;;
E6Profile:=function(G,B)
 local J,R,rows,cols,eval,sz,p,q;
 J:=Centralizer(G,B); R:=Intersection(B,Centre(G));
 rows:=Filtered(AsList(RightTransversal(G,J)),x->not x in J);
 cols:=Filtered(AsList(RightTransversal(B,R)),x->not x in R);
 eval:=List(rows,g->List(cols,x->Comm(x,g)));
 sz:=List(eval,r->Size(Union([One(G)],r)));
 p:=SortedList(List([1..Size(cols)],i->SortedList(sz{Filtered([1..Size(rows)],j->IsOne(eval[j][i]))})));
 q:=SortedList(List(cols,x->SortedList(List(Filtered(rows,g->g in Centralizer(G,x)),
    g->Index(B,Centralizer(B,g))))));
 if p<>q then Error("bad signature");fi;
 return p;
end;;
E6Run:=function()
 local n,id,G,B,g,nr,na,nb,I,T,S,b,h,d,counts;
 nr:=0;na:=0;nb:=0;counts:=[0,0];
 for n in [8,16,32,64,128] do
  for id in [1..NumberSmallGroups(n)] do
   if n=128 and id mod 83<>0 then continue;fi;
   G:=SmallGroup(n,id);
   if IsAbelian(G) then continue;fi;
   E6CD(G,counts);
   for B in NormalSubgroups(G) do
    if not IsAbelian(B) or IsSubgroup(Centre(G),B) then continue;fi;
    if IsSubgroup(Centre(G),CommutatorSubgroup(B,G)) then
     E6Profile(G,B);
     nr:=nr+1;
    fi;
    T:=Centralizer(G,B);
    for g in AsList(RightTransversal(G,T)) do
     if not g^4 in T or g^2 in T then continue;fi;
     I:=Centralizer(B,g^2);
     if not IsSubgroup(I,CommutatorSubgroup(B,Group(g^2))) then continue;fi;
     na:=na+1;
     S:=Subgroup(I,List(AsList(I),x->x*x^g));
     for b in AsList(B) do
      h:=Comm(b,g);d:=Comm(b,g^2);
      if h*h^g<>d then Error("norm");fi;
      if h in I then
       nb:=nb+1;
       if not d in S then Error("fixed vector");fi;
      fi;
     od;
    od;
   od;
  od;
 od;
 Print("profiles, square actions, fixed vectors: ",[nr,na,nb],"\n");
 Print("distinct CD pairs, positive residual displacement: ",counts,"\n");
end;;
E6Run();
E6Pencil:=function()
 local V,D,Y,rows,a,b,c,r,K,W,T,out,Q,d,f,n,matched;
 V:=GF(2)^3;D:=GF(2)^2;
 Y:=BasisVectors(Basis(D));
 rows:=Filtered(Tuples(AsList(D),3),x->RankMat(x)=2);
 out:=[[1,0],[1,1]]*One(GF(2));
 n:=0;matched:=0;
 for a in rows do for b in rows do
  c:=a+b;
  if RankMat(c)<>2 then continue;fi;
  r:=[a,b,c];K:=List(r,x->NullspaceMat(x)[1]);
  if K[1]=K[2] then continue;fi;
  n:=n+1;
  if RankMat(K)<>3 then Error("dependent kernel points");fi;
  W:=[K[1]*b,K[2]*a,K[3]*a];
  if Size(Set(W))<>3 then Error("repeated output lines");fi;
  T:=K^-1*K{[1,3,2]};
  if T*a<>a*out or T*c<>b*out then continue;fi;
  matched:=matched+1;
  Q:=Filtered(AsList(V),x->ForAll([a,b],y->(x*y)*out=x*y));
  if Set(Q)<>Set([Zero(V),K[1]]) then Error("wrong fixed-output kernel");fi;
  if Size(Filtered(Q,x->not IsZero(x) and RankMat([x*a,x*b])=1))<>1 then Error("rank");fi;
 od;od;
 Print("EE2s rank-two pencils, moving output controls: ",[n,matched],"\n");
end;;
E6Pencil();
QUIT;
