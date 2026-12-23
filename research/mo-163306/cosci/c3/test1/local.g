SkipH5:=true;;
Read("cosci/c3/test1/check.g");;

# Compute the extremal commuting pairs directly, without a CD library.
H5CD:=function(X,subs)
 local c,m,a,b;
 c:=List(subs,A->Centralizer(X,A));
 m:=Maximum(List([1..Length(c)],i->Size(c[i])*Size(subs[i])));
 a:=Filtered([1..Length(c)],i->Size(c[i])*Size(subs[i])=m);
 b:=subs{a};
 Assert(0,ForAll(a,i->Centralizer(X,c[i])=subs[i]));
 return [m,b,First(b,A->ForAll(b,B->IsSubset(A,B))),First(b,A->ForAll(b,B->IsSubset(B,A)))];
end;;
H5Section:=function(M,D)
 local G,subs,W,R,a,b,v,e,F,cm,cd,cg,A,I,i,J,num,L,B,m,f;
 G:=Filtered(MaximalSubgroups(M),g->IsSubset(g,D));
 W:=Soc2(D);R:=Soc2(M);
 Assert(0,Length(G)=3 and IsSubset(W,R) and Index(W,R)=4);
 Assert(0,ForAll(G,g->Centralizer(W,g)=R));
 subs:=AllSubgroups(M);
 cm:=H5CD(M,subs);cd:=H5CD(D,Filtered(subs,A->IsSubset(D,A)));
 Assert(0,cm[1]=cd[1] and IsSubset(cm[2],cd[2]));
 Assert(0,ForAll(cm[2],A->Index(A,Intersection(A,D))<>2));
 if not IsSubset(D,cm[3]) then
  Assert(0,Intersection(cm[3],D)=cd[3] and ClosureGroup(cm[4],W)=cd[4] and Index(cd[4],cm[4])=4);
 fi;
 for v in G do
  cg:=H5CD(v,Filtered(subs,A->IsSubset(v,A)));
  Assert(0,cg[1]=cd[1] and Length(cg[2])=Length(cd[2]) and IsSubset(cg[2],cd[2]));
 od;
 Print("local ",Size(M)," base ",Size(D)," CD m, counts ",[cm[1],Length(cm[2]),Length(cd[2])]," ");
 for e in [1,2] do
  F:=Filtered(subs,A->IsAbelian(A) and Exponent(A)<=2^e);
  L:=H5Max(Filtered(F,A->IsSubset(D,A)));m:=Size(L[1]);num:=[0,0,0,0];
  for A in F do
   B:=Intersection(A,D); i:=Index(A,B);
   if i=2 then
    Assert(0,2*Size(A)<=m);num[1]:=num[1]+1;
   elif i=4 then
    Assert(0,Size(A)<=m);num[2]:=num[2]+1;
    if Size(A)=m then
     Assert(0,ClosureGroup(B,W) in L and Intersection(A,W)=R);
     num[3]:=num[3]+1;
    fi;
   fi;
  od;
  for v in G do
   a:=H5Max(Filtered(F,A->IsSubset(v,A)));
   Assert(0,Length(a)=Length(L) and ForAll(a,A->A in L));
   num[4]:=num[4]+1;
  od;
  if e=1 and num[3]>0 then
   J:=H5Max(F);
   Assert(0,ForAll(Difference(J,L),A->ForAll(L,B->Index(A,Intersection(A,B))>2)));
   Assert(0,Index(Intersection(L),Intersection(J))>=4);
  fi;
  Print("e ",e," ",num," ");
 od;
 Print("\n");
end;;
H5RunLocal:=function()
 local X,T,D,M,Y,i,emb,A;
 X:=Image(IsomorphismPcGroup(SylowSubgroup(GL(3,4),2)));
 D:=First(AllSubgroups(X),A->Size(A)=16 and IsElementaryAbelian(A));
 H5Section(X,D);
 for i in [2,4,8] do
  Y:=DirectProduct(X,CyclicGroup(IsPcGroup,i));
  M:=ClosureGroup(Image(Embedding(Y,1),D),Image(Embedding(Y,2)));
  H5Section(Y,M);
 od;
end;;
if not IsBound(SkipH5Local) then H5RunLocal();fi;
