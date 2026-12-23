Read("../screenlib.g");;
ScreenSelfTest();;
SizeScreen([2000,1000]);;

# Solve for the entire invariant alternating space directly as matrices.
L2orbits:=function(k)
  local F,I,S,U,i,j,X,base,K,forms,gens,r,T,orbit,A,B,rk,stats;
  F:=GF(2);
  I:=IdentityMat(k,F);
  S:=NullMat(k,k,F);
  for i in [1..k-1] do S[i+1][i]:=One(F); od;
  U:=I+S;
  base:=[];
  for i in [1..k] do
    for j in [1..i-1] do
      X:=NullMat(k,k,F);
      X[i][j]:=One(F); X[j][i]:=One(F);
      Add(base,X);
    od;
  od;
  K:=NullspaceMat(List(base,B->Concatenation(TransposedMat(U)*B*U-B)));
  if Length(K)<>QuoInt(k,2) then Error("dimension ",k); fi;
  forms:=List(AsList(VectorSpace(F,K)),v->Sum([1..Length(v)],i->v[i]*base[i]));
  gens:=List([1..k-1],i->I+S^i);
  for r in [-1,5] do
    T:=U^r-I;
    Add(gens,TransposedMat(List([0..k-1],i->T^i*I[1])));
  od;
  stats:=[];
  while Length(forms)>0 do
    A:=forms[1];
    orbit:=[A];
    for B in orbit do
      for T in gens do
        X:=TransposedMat(T)*B*T;
        if not X in orbit then Add(orbit,X); fi;
      od;
    od;
    rk:=RankMat(A);
    if not ForAll(orbit,B->B in forms) or Length(orbit)<>2^Maximum(0,QuoInt(rk,2)-2) then
      Error("form orbit ",k," ",rk);
    fi;
    forms:=Filtered(forms,B->not B in orbit);
    Add(stats,[rk,Length(orbit)]);
  od;
  Print("ORBIT ",k," ",Collected(stats),"\n");
end;;
for k in [2..14] do L2orbits(k); od;
Print("ORBITS PASS\n");
QUIT_GAP(0);
