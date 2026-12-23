Read("cosci/c4/test3/graded.g");;
SplitStats3:=List([1..9],i->0);;
SplitCheck3:=function(X,H,L)
 local f,B,X0,H0,x,A,a,w,u;
 Assert(0,Index(X,H)=2 and IsSubset(H,L) and IsNormal(X,L));
 f:=NaturalHomomorphismByNormalSubgroup(X,L);
 X0:=Image(f);H0:=Image(f,H);B:=Soc2(X0);
 SplitStats3[1]:=SplitStats3[1]+1;
 if not IsTrivial(H0) and Size(B)<>2*Size(Soc2(H0)) then return;fi;
 SplitStats3[2]:=SplitStats3[2]+1;
 x:=First(GeneratorsOfGroup(B),u->not u in H0);
 Assert(0,x<>fail and ClosureGroup(H0,x)=X0);
 a:=PreImagesRepresentative(f,x);
 Assert(0,a^2 in L and IsSubset(L,CommutatorSubgroup(Group(a),X)));
 Assert(0,ClosureGroup(FrattiniSubgroup(X),L)=ClosureGroup(FrattiniSubgroup(H),L));
 if IsElementaryAbelian(L) then
  SplitStats3[3]:=SplitStats3[3]+1;
  Assert(0,CommutatorSubgroup(L,FrattiniSubgroup(X))=CommutatorSubgroup(L,FrattiniSubgroup(H)));
  if IsTrivial(CommutatorSubgroup(L,FrattiniSubgroup(H))) then
   SplitStats3[4]:=SplitStats3[4]+1;
   Assert(0,FrattiniSubgroup(FrattiniSubgroup(X))=FrattiniSubgroup(FrattiniSubgroup(H)));
  else SplitStats3[5]:=SplitStats3[5]+1;fi;
 fi;
end;;
SplitLocal3:=function(X)
 local L,H,T,y,V;
 if IsAbelian(X) or Length(AbelianInvariants(X))>5 then return;fi;
 L:=B3(X);
 for H in MaximalSubgroupClassReps(X) do
  if not IsSubset(H,L) then continue;fi;
  SplitCheck3(X,H,L);
  if Length(MaximalSubgroupClassReps(X))>5 then break;fi;
 od;
end;;
for n3 in [16,32,64,128,256,512] do
 if n3<=64 then ids3:=[1..NumberSmallGroups(n3)];elif n3<=256 then ids3:=Archive2(n3){[1..300]};else ids3:=Ids3{[4..303]};fi;
 for i3 in ids3 do SplitLocal3(SmallGroup(n3,i3));od;
 Print("n=",n3," cumulative tests,split,elementary,central,noncentral ",SplitStats3,"\n");
od;
