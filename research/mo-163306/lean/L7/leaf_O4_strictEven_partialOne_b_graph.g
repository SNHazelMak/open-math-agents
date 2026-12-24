SizeScreen([4000,24]);;
# In a central elementary extension of a four-space, enumerate all
# two-planes on which the square map vanishes.
CheckGraphL7:=function()
  local V,E,F,v,a,x,q,b,s,X,Y,U,W,w,h,r,p,all,i,j,T,G,H,
        A,B,C,count,none,three,P,f,L,Z,NS;
  V:=GF(2)^3; E:=Elements(V); v:=Basis(V)[1]; a:=Basis(V)[2];
  F:=GF(2)^4; x:=Basis(F)[1]; q:=Basis(F)[2]; b:=Basis(F)[3]; s:=Basis(F)[4];
  X:=Subspace(F,[x]); Y:=Subspace(F,[x,q]); U:=Subspace(F,[x,b]);
  P:=Subspace(F,[x,q,b]); Z:=Zero(V);
  all:=[]; T:=Filtered(Elements(F),t->not IsZero(t));
  for i in [1..15] do for j in [i+1..15] do
    W:=Subspace(F,[T[i],T[j]]);
    if not W in all then Add(all,W); fi;
  od; od;
  if Length(all)<>35 then Error("plane enumeration"); fi;
  count:=0; none:=0; three:=0;
  for w in Difference(E,[Z]) do
    for h in E do for r in E do
      f:=t->t[4]*r+t[1]*t[4]*v+t[2]*t[4]*a+t[3]*t[4]*h+t[2]*t[3]*w;
      L:=Filtered(all,G->ForAll(Elements(G),t->IsZero(f(t))));
      if not Y in L or not U in L then Error("base pair"); fi;
      count:=count+1;
      if not r in Subspace(V,[v,a]) and not w+a in [Z,v] then
        if Length(L)<>2 then Error("nonsplit branch"); fi;
        none:=none+1;
      fi;
      if IsZero(r) then
        if not h in [Z,v] then
          if Length(L)<>2 then Error("outside commutator"); fi;
          none:=none+1;
        elif not w+a in [Z,v] then
          if Length(L)<>3 then Error("wrong number of planes"); fi;
          H:=First(L,G->G<>U and G<>Y);
          if Dimension(Intersection(U,H))<>1 or Dimension(Intersection(Y,H))<>0 then
            Error("intersection graph"); fi;
          three:=three+1;
        fi;
      fi;
    od; od;
  od;
  Print("graph tests=",count," forced two=",none," forced three=",three,"\n");
  # Rank-two image h(T) forced disjoint from p in the last step of 10a.
  NS:=0;
  for p in Difference(E,[Z,v,a,v+a]) do
    for i in [Z,p] do for j in [Z,p] do
      if p in Subspace(V,[v+i,a+j]) then Error("binary graph of a map"); fi;
      NS:=NS+1;
    od; od;
  od;
  Print("disjoint projected planes=",NS,"\n");
  A:=IdentityMat(4,GF(2)); B:=IdentityMat(4,GF(2));
  A[2][3]:=One(GF(2)); B[3][4]:=One(GF(2));
  C:=Comm(A,B)-IdentityMat(4,GF(2));
  if RankMat(C)<>1 or not ForAll(C,t->t in Subspace(F,[b,s])) then Error("mixed control"); fi;
  Print("mixed control group order=",Size(Group(A,B))," bracket rank=",RankMat(C),"\n");
end;;
CheckGraphL7();
QUIT;
