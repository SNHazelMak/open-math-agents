SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
CheckPhi:=function()
  local n,i,P,N,E,v,A,D,T,x,k,m,eligible,nontrivial,strict;
  eligible:=0; nontrivial:=0; strict:=0;
  for n in [16,32,64] do
    for i in [1..Minimum(35,NumberSmallGroups(n))] do
      P:=SmallGroup(n,i);
      for N in MaximalSubgroups(P) do
        A:=FrattiniSubgroup(N);
        v:=First(Elements(P),x->not x in N and Order(x)=2);
        if v=fail then continue; fi;
        D:=CommutatorSubgroup(N,Subgroup(P,[v]));
        if not IsElementaryAbelian(D) or not IsSubset(Centralizer(P,D),A) then continue; fi;
        eligible:=eligible+1;
        if FrattiniSubgroup(P)<>A then strict:=strict+1; fi;
        if Size(FrattiniSubgroup(A))>1 then nontrivial:=nontrivial+1; fi;
        if FrattiniSubgroup(P)<>ClosureGroup(A,D) or
           FrattiniSubgroup(FrattiniSubgroup(P))<>FrattiniSubgroup(A) then
          Error("double Phi ",[n,i]);
        fi;
      od;
    od;
    Print("Through ",n," eligible=",eligible," strict=",strict," nontrivial=",nontrivial,"\n");
  od;
end;;
CheckPhi();
QUIT;
