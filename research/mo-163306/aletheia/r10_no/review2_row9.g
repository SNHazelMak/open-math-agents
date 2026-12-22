SizeScreen([4000,24]);;
Row9:=function()
  local mat,iv,A,B,C,F,s,i,x,U,a,n,h,m,actions,used;
  F:=GF(2);
  mat:=Elements(GL(4,2)); iv:=IdentityMat(4,F);
  actions:=List(Filtered(mat,x->x*x=iv and RankMat(x-iv)=2),x->x-iv);
  n:=0;
  for A in actions do
    for B in actions do
      if A*B<>B*A or RankMat(Concatenation(A,B))<>3 then continue; fi;
      C:=A+B+A*B;
      s:=Concatenation(A,B);
      if RankMat(s*A)<>1 or RankMat(s*B)<>1 or RankMat(s*C)<>1
        or RankMat(Concatenation(s*A,s*B,s*C))<>1 then Error("socle"); fi;
      n:=n+1;
    od;
  od;
  Print("ordered augmentation pairs=",n,"\n");
  for i in [[2,2,2,2],[4,2,2]] do
    U:=AbelianGroup(IsPcGroup,i); m:=0;
    for a in List(ConjugacyClasses(AutomorphismGroup(U)),Representative) do
      if 4 mod Order(a)<>0 then continue; fi;
      h:=x->Subgroup(U,List(GeneratorsOfGroup(x),z->z^-1*Image(a,z)));
      if Size(h(U))<>8 or Exponent(h(U))<>2 then continue; fi;
      if Size(h(h(U)))<>4 or Size(h(h(h(U))))<>2 then Error("successive images"); fi;
      m:=m+1;
    od;
    Print("U=",i," classes with elementary image of order eight=",m,"\n");
  od;
  Print("DONE review2_row9.g\n");
end;;
Row9();
QUIT;
