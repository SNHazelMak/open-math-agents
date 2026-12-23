Read("cosci/c4/test3/graded.g");;
Ds3:=List([1..7],i->0);;
DerLocal3:=function(X)
 local H,L,A,Q,C,J,F,F0,T,Z,a;
 if IsAbelian(X) or Length(AbelianInvariants(X))>5 then return;fi;
 for H in MaximalSubgroupClassReps(X) do
  Ds3[1]:=Ds3[1]+1;L:=B3(H);
  if ClosureGroup(L,DerivedSubgroup(H))<>ClosureGroup(L,DerivedSubgroup(X)) then continue;fi;
  Ds3[2]:=Ds3[2]+1;
  C:=Centralizer(H,L);J:=Centralizer(X,L);
  Assert(0,CommutatorSubgroup(J,DerivedSubgroup(X))=CommutatorSubgroup(J,DerivedSubgroup(H)));
  a:=First(GeneratorsOfGroup(J),x->not x in H);
  if a=fail or not IsTrivial(CommutatorSubgroup(Group(a),DerivedSubgroup(H))) then continue;fi;
  Ds3[3]:=Ds3[3]+1;
  F:=CommutatorSubgroup(J,DerivedSubgroup(X));F0:=CommutatorSubgroup(C,DerivedSubgroup(H));
  Assert(0,F=F0);
  if not IsTrivial(F0) then Ds3[4]:=Ds3[4]+1;
  elif IsElementaryAbelian(DerivedSubgroup(H)) and Soc2(C)=L then
   Ds3[5]:=Ds3[5]+1;
   Assert(0,IsSubset(L,DerivedSubgroup(X)));
  fi;
  if IsElementaryAbelian(FrattiniSubgroup(X)) and IsSubset(Centre(X),CommutatorSubgroup(Group(a),C)) and a^2 in Centre(X) then
   Ds3[6]:=Ds3[6]+1;
   if IsTrivial(CommutatorSubgroup(Group(a),FrattiniSubgroup(C))) then
    Assert(0,CommutatorSubgroup(FrattiniSubgroup(J),X)=CommutatorSubgroup(FrattiniSubgroup(C),H));
   fi;
  fi;
  break;
 od;
end;;
for n3 in [16,32,64,128,256,512] do
 if n3<=64 then ids3:=[1..NumberSmallGroups(n3)];elif n3<=256 then ids3:=Archive2(n3){[1..300]};else ids3:=Ids3{[4..303]};fi;
 for i3 in ids3 do DerLocal3(SmallGroup(n3,i3));od;
 Print("n=",n3," cumulative extensions,split,centralizing,nontrivial,forced,centralPhi ",Ds3,"\n");
od;
