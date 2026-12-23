SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
PartialOneActions:=function()
  local F,cnt,check,ord,i,G,t,T,I,C,B,g,x,h,r,d,u,s,z,Z,R,U,A,J,L,k,a,
    w,e,b,p,v,q,pts,aff,tr,gens,n,N,P,Vs,Ws,bs,y,K,j,lines,top,base,odd,
    c,shear,Delta,now,E,X,H;
  F:=GF(2); cnt:=rec(); now:=Runtime();
  check:=function(key,cond)
    if not cond then Error(key," ",[ord,i]); fi;
    if not IsBound(cnt.(key)) then cnt.(key):=0; fi;
    cnt.(key):=cnt.(key)+1;
  end;
  Delta:=function(c,x,m) return Comm(Comm(c,x^m),x^m); end;
  shear:=function(C,x,m) return ForAll(GeneratorsOfGroup(C),c->Delta(c,x,m)=One(C)); end;
  # Affine permutation controls with a faithful cyclic action on I.
  for d in [3,4,5] do
    r:=d+2; e:=IdentityMat(r,F); pts:=Elements(F^r);
    aff:=m->Permutation(m,pts,OnRight);
    tr:=v->PermList(List(pts,y->Position(pts,y+v)));
    T:=MutableCopyMat(e);
    for i in [2..d] do T[i][i-1]:=One(F); od;
    t:=aff(T);
    C:=Group(List(e,tr));
    I:=Group(List(e{[1..r-1]},tr));
    bs:=[()];
    for v in [e[1],e[r-1],e[1]+e[r-1]] do
      A:=MutableCopyMat(e); A[r]:=e[r]+v; Add(bs,aff(A));
    od;
    B:=ClosureGroup(I,Group(bs));
    N:=ClosureGroup(C,t); P:=ClosureGroup(N,Group(bs));
    ord:=Size(P); n:=Order(t)/2;
    U:=Centralizer(I,t^2); R:=Centralizer(I,t);
    check("fixed",Index(U,R)=2 and Centralizer(I,t^2)=U);
    check("ambient",Centralizer(P,I)=ClosureGroup(B,C));
    lines:=List(bs{[2..4]},b->ClosureGroup(N,b));
    for X in Concatenation([N],lines) do
      H:=Subgroup(X,Filtered(Elements(X),x->shear(C,x,n/2)));
      check("cut",Index(X,H)=2 and t^2 in H and not t in H);
      if X<>N then
        check("lineCentre",Centre(H)=U);
      fi;
    od;
    E:=Centralizer(I,t^4);
    if d=3 then
      check("transportEnd",Index(E,U)=2 and
        CommutatorSubgroup(E,Group(t^2))=CommutatorSubgroup(U,Group(t)));
    else
      check("incompatibleCentre",Index(E,U)>2);
    fi;
    for j in [1,2,4] do
      for h in [0..Order(t)-1] do
        for c in GeneratorsOfGroup(C) do
          check("pencil",Product(List(bs,b->Delta(c,b*t^h,j)))=One(C));
        od;
      od;
    od;
    Print("Action control ",ord,"; Q=",Order(t),"; cut m=",n/2,"\n");
  od;
  # Noncommuting actions and unequal exponents: check the pencil on small groups.
  for ord in [16,32,64] do
    for i in [1..Minimum(40,NumberSmallGroups(ord))] do
      if Runtime()-now>120000 then return cnt; fi;
      G:=SmallGroup(ord,i);
      if IsAbelian(G) then continue; fi;
      L:=Filtered(NormalSubgroups(G),IsAbelian);
      for C in L do
        if Centralizer(G,C)<>C then continue; fi;
        for B in L do
          if IsSubset(C,B) then continue; fi;
          for t in GeneratorsOfGroup(G) do
            for x in GeneratorsOfGroup(B) do
              for y in GeneratorsOfGroup(B) do
                if y=x then continue; fi;
                for c in GeneratorsOfGroup(C) do
                  for j in [1,2] do
                    a:=Delta(c,x*t,j); b:=Delta(c,y*t,j);
                    check("smallPencil",a*b=Delta(c,t,j)*Delta(c,x*y*t,j));
                    if a<>Delta(c,t,j) then check("movingPencil",b in C); fi;
                  od;
                od;
              od;
            od;
          od;
        od;
      od;
    od;
    Print("Pencils through ",ord,": ",cnt,"\n");
  od;
  return cnt;
end;;
Print("Final: ",PartialOneActions(),"\n");
QUIT;
