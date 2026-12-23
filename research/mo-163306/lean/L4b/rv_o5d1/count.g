SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
cnt:=function(n)
  local i,P,subs,M,N,a,b,c,d,e;
  a:=0;b:=0;c:=0;d:=0;e:=0;
  for i in [1..NrSmallGroups(n)] do
    P:=SmallGroup(n,i);
    if IsAbelian(P) then continue; fi;
    subs:=Filtered(NormalSubgroups(P),X->Index(P,X)=4);
    for M in Filtered(subs,X->IsCyclic(P/X)) do
      for N in Filtered(subs,X->not IsCyclic(P/X)) do
        if Index(M,Intersection(M,N))<>4 then continue; fi;
        a:=a+1;
        if IdGroup(M)=IdGroup(N) then b:=b+1; fi;
        if IsSubset(N,FrattiniSubgroup(P)) then c:=c+1; fi;
      od;
    od;
  od;
  Print(n," conf=",a," iso=",b," NcontainsPhi=",c,"\n");
end;;
cnt(32); cnt(64);
QUIT;
