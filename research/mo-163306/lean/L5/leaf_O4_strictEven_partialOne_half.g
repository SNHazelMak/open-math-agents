SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
CheckHalf:=function()
  local n,i,P,X,A,C,f,subs,U,V,S,T,J,F,half,pairs,meets,disjoint,fixed,
    strict,now,k,r,g,h,order,preim,q,D,Count,test,Ab,e,pts,u,v,a,b;
  pairs:=0; meets:=0; disjoint:=0; fixed:=0; strict:=0; now:=Runtime();
  for n in [16,32,64] do
    for i in [1..Minimum(40,NumberSmallGroups(n))] do
      if Runtime()-now>120000 then return; fi;
      P:=SmallGroup(n,i);
      if IsAbelian(P) then continue; fi;
      Ab:=Filtered(NormalSubgroups(P),H->IsAbelian(H) and Centralizer(P,H)=H);
      for A in Ab do
        f:=NaturalHomomorphismByNormalSubgroup(P,A);
        subs:=List(AllSubgroups(Image(f)),H->PreImage(f,H));
        if ForAny(subs,H->H<>A and Index(A,Centralizer(A,H))<=Index(H,A)) then continue; fi;
        strict:=strict+1;
        half:=Filtered(subs,H->Index(A,Centralizer(A,H))=2*Index(H,A));
        for U in half do
          for V in half do
            pairs:=pairs+1;
            S:=Intersection(U,V);
            J:=ClosureGroup(U,V);
            if S<>A then
              meets:=meets+1;
              if not (S in half and J in half) then Error("half meet"); fi;
            elif IsNormal(P,U) then
              disjoint:=disjoint+1;
              if Index(V,A)>Index(P,U) then Error("disjoint"); fi;
            fi;
          od;
          if not IsNormal(P,U) then continue; fi;
          C:=Centralizer(A,U);
          for V in Filtered(subs,H->IsSubset(H,U)) do
            fixed:=fixed+1;
            k:=Index(C,Centralizer(C,V)); r:=Index(V,U);
            if k<r or ((k=r)<>(V in half)) then Error("fixed cost"); fi;
          od;
        od;
      od;
    od;
    Print("Through ",n," strict=",strict," half pairs=",pairs," meets=",meets," disjoint=",disjoint," fixed=",fixed,"\n");
  od;
  e:=IdentityMat(5,GF(2)); pts:=Elements(GF(2)^5);
  u:=MutableCopyMat(e); v:=MutableCopyMat(e);
  u[1]:=e[1]+e[4]; u[2]:=e[2]+e[5];
  v[2]:=e[2]+e[4]; v[3]:=e[3]+e[5];
  a:=Permutation(u,pts,OnRight); b:=Permutation(v,pts,OnRight);
  A:=Group(List(e,t->PermList(List(pts,y->Position(pts,y+t)))));
  P:=ClosureGroup(A,Group(a,b));
  half:=List([a,b,a*b],x->ClosureGroup(A,x)); Add(half,P);
  if Size(P)<>128 or not ForAll(half,H->Index(A,Centralizer(A,H))=2*Index(H,A))
      then Error("affine half control"); fi;
  for U in half do
    for V in half do
      if U=V or U=P or V=P then continue; fi;
      if Intersection(U,V)<>A or Index(V,A)<>Index(P,U) then Error("affine disjoint"); fi;
    od;
  od;
  Print("Affine control: 6 ordered disjoint pairs, each at equality\n");
end;;
CheckHalf();
QUIT;
