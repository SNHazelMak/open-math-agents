SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# Independent finite test of the three-step linear obstruction.
# Rows of operators act on the right. Last three coordinates a,b,c are active.
# The output space has dimension 3, operators kill the output space.
ChainScreen3:=function()
 local V,zero,p,p2,p3,k,j,a,b,A,B,C,op,x,y,z,r,rows,st,im,sol,row;
 V:=AsList(GF(2)^3);zero:=Zero(V[1]);p:=V[2];
 st:=[0,0,0,0,0];
 for p2 in Difference(V,[p,zero]) do
  for p3 in Difference(V,[p2]) do
   for k in V do
    B:=[zero,p2,k];
    if RankMat(B)<>2 or RankMat(Concatenation(B,[p]))<>3 then continue;fi;
    C:=[zero,zero,p];
    for j in V do
     for a in V do
      A:=[p3,j,a];st[1]:=st[1]+1;
      if p3=zero then st[2]:=st[2]+1;elif p3=p then st[3]:=st[3]+1;fi;
      rows:=[];
      for y in V do
       if y*B<>zero then continue;fi;
       for z in V do
        if z*C<>zero or z*B<>y*C then continue;fi;
        for x in V do
         if x*B=y*A and x*C=z*A then
          Assert(0,x*B=zero and x*A in [p3,zero]);AddSet(rows,x*A);
         fi;
        od;
       od;
      od;
      Assert(0,Length(rows)<=2);if Length(rows)=2 then st[4]:=st[4]+1;fi;
     od;
    od;
   od;
  od;
 od;
 Print("three-step flags: all, zero end, repeated p, line achievable: ",st,"\n");
end;;
ChainScreen3();
