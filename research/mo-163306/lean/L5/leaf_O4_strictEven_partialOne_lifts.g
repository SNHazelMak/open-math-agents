SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
CheckLifts:=function()
  local ord,i,G,X,E,A,Y,R,b,z,w,a,v,H,K,n,now,tests,ranks,active,m,
    B,C,I,c,d,e,s,u,j,p,q,y,t,k,l,trial,sol,high,low,mid,top;
  now:=Runtime(); tests:=0; active:=0; ranks:=0;
  for ord in [16,32,64] do
    for i in [1..Minimum(24,NumberSmallGroups(ord))] do
      if Runtime()-now>90000 then break; fi;
      G:=SmallGroup(ord,i);
      if IsAbelian(G) then continue; fi;
      for C in Filtered(NormalSubgroups(G),X->IsAbelian(X) and not IsElementaryAbelian(X)) do
        E:=Subgroup(C,Filtered(Elements(C),x->x^2=One(G)));
        for b in Filtered(Elements(G),x->x^2 in C and Index(E,Centralizer(E,x))=2) do
          tests:=tests+1;
          n:=Number(Elements(C),x->(b*x)^2=One(G));
          if n>0 then active:=active+1; fi;
          if n<>Number(Elements(C),x->b^2*x^2*Comm(x,b)=One(G)) then Error("lift formula"); fi;
          if not ForAll(Elements(C),x->Index(E,Centralizer(E,b*x))=2) then Error("rank"); fi;
          ranks:=ranks+1;
        od;
      od;
    od;
  od;
  Print("Cosets=",tests," with involutions=",active," ranks=",ranks,"\n");
  # Central extension controls. d and e are independent primitive squares,
  # n is a further elementary coordinate, w,c the two extra classes.
  for m in [4,8,16] do
    I:=AbelianGroup([m/2,m/2,2]); d:=GeneratorsOfGroup(I)[1]; e:=GeneratorsOfGroup(I)[2];
    A:=Filtered(Elements(I),x->x^2=One(I));
    mid:=Subgroup(I,List(GeneratorsOfGroup(I),x->x^2));
    trial:=0; high:=0; low:=0;
    for z in A do
      for y in A do
        if z=One(I) or y=One(I) or z=y then continue; fi;
        for v in [One(I),d] do
          trial:=trial+1; sol:=0;
          for j in [0,1] do
            for k in [0,1] do
              p:=v*e^j*y^j*z^k;
              n:=Number(Elements(I),x->p*x^2=One(I));
              if n<>0 and n<>Size(A) then Error("fibre"); fi;
              if (n<>0)<>(p in mid) then Error("square criterion"); fi;
              sol:=sol+n;
            od;
          od;
          if sol>0 and v=d then high:=high+1; fi;
          if sol>0 and v=One(I) then low:=low+1; fi;
        od;
      od;
    od;
    if m>4 and high>0 then Error("power cut"); fi;
    Print("Exponent=",m," trials=",trial," high=",high," low=",low,"\n");
  od;
end;;
CheckLifts();
QUIT;
