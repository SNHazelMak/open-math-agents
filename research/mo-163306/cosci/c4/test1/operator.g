SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# K_M = I plus a two-dimensional complement; t-1 has rank 1 on
# I. The square and the independent line both have kernel I.
Op4:=function(n)
 local F,J,L,rows,a,b,T,Y,B,C,X,d,V,c,h,good,im,seen,i,j,U,E,r;
 F:=GF(2);E:=IdentityMat(n,F);U:=NullMat(n,n,F);U[1]:=E[2];
 rows:=List(Tuples(Elements(F),n-2),row->Concatenation(row,[Zero(F),Zero(F)]));
 V:=Filtered(rows,x->not IsZero(x));good:=[0,0,0,0];seen:=0;
 # With the quotient action in Jordan form, all t-1 are represented.
 # For a nonzero Jordan block the image of the fixed quotient vector
 # under a commuting injective map must be e_2.
 for d in [0,1] do
  for a in rows do for b in rows do
   T:=StructuralCopy(U);T[n-1]:=a;T[n]:=b+d*E[n-1];B:=T*T;
   good[1]:=good[1]+1;
   if RankMat(B)<>2 then continue;fi;
   Assert(0,d=1 and B[n-1]=E[2] and RankMat(B*B)=0);
   good[2]:=good[2]+1;
  od;od;
 od;
 for a in V do for b in V do
  if a=b then continue;fi;
  C:=NullMat(n,n,F);C[n-1]:=a;C[n]:=b;T:=StructuralCopy(U);T[n]:=E[n-1];
  if T*C=C*T then
   good[3]:=good[3]+1;
   Assert(0,C[n-1]=E[2]);
   if C[n-1]<>E[2] then good[4]:=good[4]+1;fi;
  fi;
 od;od;
 Print("operator |K_M| ",2^n," [maps,rank2 squares,independent-map inputs commuting,exceptions] ",good,"\n");
end;;
for n4 in [4..9] do Op4(n4);od;
