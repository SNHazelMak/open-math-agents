SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
CheckUniform:=function()
  local n,i,G,B,E,H,Z,x,y,K,J,j,total,nonzero,now,checks,v,q,a,d,e,u,F,z,h;
  now:=Runtime(); total:=0; nonzero:=0; checks:=0;
  for n in [16,32,64] do
    for i in [1..Minimum(NumberSmallGroups(n),35)] do
      if Runtime()-now>90000 then break; fi;
      G:=SmallGroup(n,i);
      if IsAbelian(G) then continue; fi;
      for B in Filtered(NormalSubgroups(G),X->IsAbelian(X)) do
        E:=Subgroup(B,Filtered(Elements(B),x->x^2=One(G)));
        H:=Centralizer(G,E);
        for y in Filtered(Elements(H),x->not x in B) do
          for x in Elements(B) do
            if Comm(x^2,y)<>One(G) then continue; fi;
            total:=total+1;
            if Comm(x,y)<>One(G) then nonzero:=nonzero+1; fi;
            if (x*y)^4<>x^4*y^4 or (x*y)^8<>x^8*y^8 then Error("uniform power"); fi;
          od;
        od;
      od;
    od;
    Print("Through ",n," product tests=",total," moving=",nonzero,"\n");
  od;
  F:=GF(2);
  for n in [3,4] do
    v:=F^n; z:=Basis(v)[1];
    for y in Elements(v) do
      if y[2]=Zero(F) then continue; fi;
      for e in Elements(v) do
        if e[2]<>Zero(F) then continue; fi;
        for a in [Zero(F),One(F)] do
          d:=a*z+y+e;
          h:=d+d[2]*z;
          checks:=checks+1;
          if h=d then Error("moving-action lift"); fi;
        od;
      od;
    od;
  od;
  Print("Moving-action exclusions=",checks,"\n");
end;;
CheckUniform();
QUIT;
