Read("cosci/c4/test3/max.g");;
Iverson3:=function(b) if b then return 1;fi;return 0;end;;
MR3:=function(a) if IsEmpty(a) then return 0;fi;return RankMat(a);end;;
Trans3:=function(X,A)
 local maps,h,g,labels,w,ims,i,Q;
 g:=IndependentGeneratorsOfAbelianGroup(A);
 maps:=Set(AsList(RightTransversal(X,Centralizer(X,A))),x->List(g,a->Comm(a,x)));
 labels:=[];
 for h in maps do
  w:=Filtered(Set(h),a->not IsOne(a));
  if Length(w)=1 then Add(labels,[w[1],List(h,a->Iverson3(a<>One(X))*Z(2))]);fi;
 od;
 return labels;
end;;
Rstats3:=List([1..11],i->0);;
Extra3:=function(P,M,N,G,D,I,Y,Z,w,z,y)
 local L,CM,CN,MM,NN,l,m,n,ell,R,Mlabels,Nlabels,H,K,F,A,Q,d,other,v,b,e,c,s,t,h,x;
 if IsOne(Comm(w,z)) then return;fi;
 Rstats3[1]:=Rstats3[1]+1;
 L:=MaxE3(D)[2];CM:=Centralizer(M,L);CN:=Centralizer(N,L);
 if Index(CM,Intersection(CM,D))<>4 or Index(CN,Intersection(CN,D))<>2 then return;fi;
 Rstats3[2]:=Rstats3[2]+1;
 MM:=ClosureGroup(L,z);NN:=ClosureGroup(L,w);R:=Soc2(P);
 ell:=CommutatorSubgroup(CM,Group(z));
 Assert(0,Size(ell)=2 and IsSubset(R,ell));
 e:=First(GeneratorsOfGroup(ell),a->not IsOne(a));
 Mlabels:=Trans3(M,MM);Nlabels:=Trans3(N,NN);
 m:=List(Mlabels,x->x[1]);n:=List(Nlabels,x->x[1]);
 Assert(0,Length(m)=Length(n) and e in m);
 for x in Set(m) do
  if x<>e then Assert(0,Number(m,a->a=x)<=Number(n,a->a=x));fi;
 od;
 if not e in Subgroup(P,n) then
  Rstats3[3]:=Rstats3[3]+1;
  Assert(0,Number(m,a->a=e)=1);
  other:=Filtered(Set(n),a->Number(m,b->b=a)<Number(n,b->b=a));
  Assert(0,Length(other)=1 and Number(n,b->b=other[1])=1);
  Assert(0,not other[1] in Subgroup(P,Filtered(n,a->a<>other[1])));
  Assert(0,MR3(List(Nlabels,x->x[2]))=1+MR3(List(Filtered(Nlabels,x->x[1]<>other[1]),x->x[2])));
 fi;
 if not IsElementaryAbelian(FrattiniSubgroup(P)) or not IsSubset(L,DerivedSubgroup(P)) then return;fi;
 Rstats3[4]:=Rstats3[4]+1;
 F:=ClosureGroup(FrattiniSubgroup(D),L);
 A:=ClosureGroup(F,w);
 for h in G do
  if ClosureGroup(FrattiniSubgroup(h),L)<>A then continue;fi;
  Rstats3[5]:=Rstats3[5]+1;
  for x in AsList(CN) do
   Assert(0,CommutatorSubgroup(Group(x),FrattiniSubgroup(h))=CommutatorSubgroup(Group(x),F));
  od;
  for x in AsList(Centralizer(h,F)) do
   if x in N then continue;fi;
   Rstats3[6]:=Rstats3[6]+1;
   for t in GeneratorsOfGroup(N) do
    if not t^2 in D then Assert(0,Comm(Comm(x,t),t)=Comm(x,w));fi;
   od;
  od;
 od;
end;;
for n3 in [16,32,64,128] do Sweep3(n3,Archive2(n3),50000);Print(Rstats3,"\n");od;
Sweep3(256,Concatenation([1736,3755],Difference(Archive2(256),[1736,3755])),40000);Print(Rstats3,"\n");
Sweep3(512,Ids3,30000);Print(Rstats3,"\n");
