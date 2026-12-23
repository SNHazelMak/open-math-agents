SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
norm52:=function(n,ids)
  local i,P,N,M,A,D,X,H,F,g,v,gs,dirs,T,U,out,j,c,Ms,Ns,L,Z;
  c:=[0,0,0,0,0]; T:=Runtime();
  for i in ids do
    if Runtime()-T>70000 then break; fi;
    P:=SmallGroup(n,i); c[1]:=c[1]+1;
    if RankPGroup(P)<3 or Maximum(AbelianInvariants(P))<4 then continue; fi;
    X:=DerivedSubgroup(P); A:=FrattiniSubgroup(P); gs:=MaximalSubgroups(P);
    Ms:=[]; Ns:=[];
    for g in gs do for U in MaximalSubgroups(g) do
      if not IsSubgroup(U,X) then continue; fi;
      if IsSubgroup(U,A) then
        if not U in Ns then Add(Ns,U); fi;
      else Add(Ms,U); fi;
    od;od;
    out:=Filtered(AsList(P),x->Order(x)=2);
    for N in Ns do
      dirs:=Filtered(gs,g->IsSubgroup(g,N));
      if not ForAll(dirs,g->ForAny(out,x->x in g and not x in N)) then continue; fi;
      F:=DerivedSubgroup(N);
      for M in Ms do
        D:=Intersection(M,N);
        if Index(P,D)<>16 then continue; fi;
        L:=ClosureGroup(DerivedSubgroup(M),F);
        if not IsSubgroup(L,FrattiniSubgroup(D)) then continue; fi;
        if ForAny(out,x->x in N and not x in D) then j:=2;
        elif not ForAny(out,x->x in M and not x in D) then j:=3;
        else j:=4; fi;
        c[j]:=c[j]+1;
        if not IsSubgroup(L,Intersection(FrattiniSubgroup(N),D)) then
          if j<>4 then Error("norm"); fi;
          c[5]:=c[5]+1;
        fi;
      od;
    od;
  od;
  Print(n," [groups, N involution, shifted, unguarded, unguarded failures] ",c,"\n");
end;;
for n52 in [16,32,64] do norm52(n52,[1..NrSmallGroups(n52)]); od;
norm52(128,[1..250]); norm52(256,List([0..578],j->1+97*j));
Print("NORM DONE\n");
QUIT;
