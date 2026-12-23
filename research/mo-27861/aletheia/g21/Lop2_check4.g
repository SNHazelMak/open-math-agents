Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
# Independent rank-two module tests, including the sharp h<r case
# absent in the small catalogue. Basis the monomials X^i Y^j of total
# degree at least l, in F_p[X,Y]/(X^p,Y^p).
Lop2ideals:=function(p)
 local l,b,q,k,X,Y,i,ix,iy,N,M,r,h,z,A,B,a,C,j,u;
 q:=GF(p);
 for l in [0..2*p-2] do
  b:=Filtered(Cartesian([0..p-1],[0..p-1]),u->Sum(u)>=l); k:=Length(b);
  X:=NullMat(k,k,q); Y:=NullMat(k,k,q);
  for i in [1..k] do
   ix:=Position(b,b[i]+[1,0]); iy:=Position(b,b[i]+[0,1]);
   if ix<>fail then X[i][ix]:=One(q); fi;
   if iy<>fail then Y[i][iy]:=One(q); fi;
  od;
  N:=X^(p-1); M:=Y^(p-1); z:=NullMat(k,k,q);
  r:=k-RankMat(Concatenation(TransposedMat(X),TransposedMat(Y)));
  A:=List([1..k],i->Concatenation(N[i],z[i],Y[i]));
  B:=List([1..k],i->Concatenation(z[i],M[i],-X[i]));
  h:=2*k-RankMat(Concatenation(A,B))-k+r;
  if r<>1 or h<>Minimum(l,2*p-l) or k<r+(r-h)*(p^2-1) then Error("module dimensions"); fi;
  if l>=p and h<=r then Error("short module"); fi;
  if h<r then
   C:=IdentityMat(k,q);
   for a in [0..p] do
    if a=p then A:=Y; B:=X;
    else A:=(C+X)*(C+Y)^a-C; B:=Y; fi;
    if RankMat(NullspaceMat(A)*B^(p-1))<r-h then Error("norm"); fi;
   od;
  fi;
  Print("IDEAL ",[p,l]," dim=",k," r=",r," h=",h,"\n");
 od;
end;
for p in [3,5,7] do Lop2ideals(p); od;
Print("COMPLETE\n");
QUIT_GAP(0);
