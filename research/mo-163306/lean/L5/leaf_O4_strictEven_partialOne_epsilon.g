SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
CheckEpsilon:=function()
  local n,i,P,O,H,A,C,W,D,T,S,lst,num,moving,fixed,central,x,t,now;
  now:=Runtime(); num:=0; moving:=0; fixed:=0; central:=0;
  for n in [16,32,64] do
    for i in [1..NumberSmallGroups(n)] do
      if Runtime()-now>120000 then Print("Limit at ",[n,i],"\n"); return; fi;
      P:=SmallGroup(n,i);
      if IsAbelian(P) then continue; fi;
      lst:=NormalSubgroups(P);
      O:=Filtered(lst,X->Size(X)=4 and IsElementaryAbelian(X));
      H:=Filtered(lst,X->Index(P,X)=4 and IsCyclic(P/X));
      D:=DerivedSubgroup(P);
      for A in H do
        T:=DerivedSubgroup(A);
        for C in O do
          W:=Intersection(A,C);
          if Size(W)<>2 or Size(T)*Size(Intersection(D,C))<>Size(D) then continue; fi;
          num:=num+1;
          if not IsSubset(Centralizer(P,C),A) then
            moving:=moving+1;
            if not IsSubset(T,W) then Error("derived cut",[n,i]); fi;
          fi;
          if IsSubset(Centre(P),C) then continue; fi;
          for t in Filtered(Elements(P),x->x^2 in C and not x^2 in A) do
            for x in GeneratorsOfGroup(P) do
              if Comm(t,x) in C then
                fixed:=fixed+1;
                if not IsSubset(Centralizer(P,x),C) then Error("odd centralizer",[n,i]); fi;
              fi;
            od;
            if ForAll(GeneratorsOfGroup(P),x->Comm(t,x) in C) then
              central:=central+1;
            fi;
          od;
        od;
      od;
    od;
    Print("Through order ",n,": tests=",num," moving=",moving," fixed=",fixed," forbidden=",central,"\n");
  od;
end;;
CheckEpsilon();
QUIT;
