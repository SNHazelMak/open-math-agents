SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
CheckRanks:=function()
  local ord,i,G,A,H,X,Y,V,R,x,y,b,h,low,now,left,right,checks,moving,
    roots,prod,planes,Z,rank,span,n,gens;
  now:=Runtime(); checks:=0; moving:=0; roots:=0;
  rank:=function(E,g) return Index(E,Centralizer(E,g)); end;
  span:=function(E,F,k)
    return CommutatorSubgroup(E,Subgroup(F,Filtered(Elements(F),g->rank(E,g)<=k)));
  end;
  for ord in [16,32,64] do
    for i in [1..Minimum(NumberSmallGroups(ord),12)] do
      if Runtime()-now>180000 then Print("Limit reached ",[ord,i],"\n"); return; fi;
      G:=SmallGroup(ord,i);
      if IsAbelian(G) then continue; fi;
      for X in Filtered(NormalSubgroups(G),U->IsElementaryAbelian(U)) do
        Y:=CommutatorSubgroup(X,G);
        if Size(Y)=1 or Size(X)>16 then continue; fi;
        for A in MaximalSubgroups(X) do
          if not IsSubset(A,Y) then continue; fi;
          R:=span(A,G,2);
          for x in Elements(G) do
            if rank(X,x^2)=1 or rank(A,x^2)<>1 then continue; fi;
            roots:=roots+1;
            if rank(X,x)<=4 and not IsSubset(R,CommutatorSubgroup(X,Subgroup(G,[x^2]))) then
              Error("root bound",[ord,i]);
            fi;
          od;
          for H in MaximalSubgroups(G) do
            if not IsSubset(H,X) then continue; fi;
            b:=First(Elements(X),x->not x in A and x in Centre(H));
            y:=First(Elements(G),x->not x in H and x in Centralizer(G,A));
            if b<>fail and y<>fail then
                left:=span(X,G,2);
                right:=ClosureGroup(span(A,H,2),Comm(b,y));
                if left<>right then Error("exterior rank",[ord,i]); fi;
                checks:=checks+1;
                if left<>span(A,H,2) then moving:=moving+1; fi;
            fi;
          od;
        od;
      od;
    od;
    Print("Through ",ord," pencils=",checks," strict=",moving," roots=",roots,"\n");
  od;
  # Explicit noncommuting unitriangular actions, including a rank-two root.
  prod:=0; planes:=0;
  for n in [3,4] do
    gens:=[]; Z:=GF(2);
    for i in [1..n-1] do
      h:=IdentityMat(n,Z); h[i][i+1]:=One(Z); Add(gens,h);
    od;
    G:=Group(gens); V:=Z^n; A:=Subspace(V,BasisVectors(Basis(V)){[2..n]});
    for x in Elements(G) do
      low:=x-One(G);
      if RankMat(low^2)=0 or RankMat((low^2){[2..n]})<>0 then continue; fi;
      if not IsSubset(Subspace(V,List(BasisVectors(Basis(A)),v->v*low)),
                        Subspace(V,List([1..n],j->(low^2)[j]))) then Error("square movement"); fi;
      prod:=prod+1;
      if RankMat(low)=2 then
        if RankMat(low{[2..n]})<>1 then Error("root gap"); fi;
        planes:=planes+1;
      fi;
    od;
  od;
  Print("Unitriangular moving squares=",prod," rank-two roots=",planes,"\n");
end;;
CheckRanks();
QUIT;
