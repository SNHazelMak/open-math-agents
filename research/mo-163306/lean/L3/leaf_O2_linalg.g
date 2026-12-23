SizeScreen([4000,24]);
F:=GF(2);; bad1:=0;; bad2:=0;; tot1:=0;; tot2:=0;;
rk:=function(m) if Length(m)=0 then return 0; fi; return RankMat(m); end;;
colsp:=function(m) return TransposedMat(m); end;;
for trial in [1..1500] do
  d:=Random([3..6]);
  # random upper unitriangular involutions that commute
  repeat
    A:=IdentityMat(d,F); for i in [1..d] do for j in [i+1..d] do A[i][j]:=Random(F); od; od;
  until A^2=IdentityMat(d,F);
  repeat
    B:=IdentityMat(d,F); for i in [1..d] do for j in [i+1..d] do B[i][j]:=Random(F); od; od;
  until B^2=IdentityMat(d,F) and A*B=B*A;
  I:=IdentityMat(d,F); MX:=A-I; MY:=B-I; MZ:=A*B-I;
  cx:=rk(MX); cy:=rk(MY); cxy:=rk(Concatenation(TransposedMat(MX),TransposedMat(MY)));
  # codim of C^A cap C^B = rank of stacked [X;Y]
  cc:=rk(Concatenation(MX,MY));
  sumsp:=rk(Concatenation(TransposedMat(MX),TransposedMat(MY)));
  if cc=cx+cy then tot1:=tot1+1;
    if rk(MZ)<>sumsp or rk(Concatenation(TransposedMat(MZ),TransposedMat(MX),TransposedMat(MY)))<>sumsp then bad1:=bad1+1; fi;
  fi;
  if rk(Concatenation(TransposedMat(MZ),TransposedMat(MY)))=rk(MY) and rk(MZ)=rk(MY) then tot2:=tot2+1;
    if rk(Concatenation(TransposedMat(MX),TransposedMat(MY)))<>rk(MY) then bad2:=bad2+1; fi;
  fi;
od;
Print("claim1 tested ",tot1," bad ",bad1,"\n");
Print("claim2 tested ",tot2," bad ",bad2,"\n");
QUIT;


