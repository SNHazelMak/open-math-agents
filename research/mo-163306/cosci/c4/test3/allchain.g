SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# Binary test of the descending-flag argument for arbitrary chain lengths.
# The columns in the last k positions have rank one; the next column carries
# the second independent coefficient. Use periodically repeated leading
# coefficients as well as independent ones. Actions vanish on the output.
CheckFlag3:=function(m,k,d,u,seed)
 local e,V,j,i,p,B,X,F,t,n,a,mat,col,row,r,s,w,g,z,h,flags,diag;
 V:=GF(2);e:=IdentityMat(d,V);z:=Zero(e[1]);p:=i->e[1+((m-i) mod d)];
 B:=List([1..m],i->List([1..m],j->ShallowCopy(z)));
 for i in [1..m] do
  B[i][i]:=p(i);
  for j in [i+1..m] do
   if j-i<k then B[i][j]:=p(i)*((j-i+seed) mod 2);
   elif j-i=k then B[i][j]:=List([1..d],a->u[1+((a-1-m+j) mod d)]);
   else B[i][j]:=List([1..d],a->Random(V));fi;
  od;
 od;
 # b_i is represented by m binary variables. Stack the symmetric and
 # zero diagonal conditions, then find the dimension of the possible A1 b1.
 mat:=[];
 for i in [1..m] do
  for j in [i..m] do
   if i=1 and j=1 then continue;fi;
   for a in [1..d] do
    row:=List([1..m*m],t->Zero(V));
    for col in [1..m] do
     row[(j-1)*m+col]:=B[i][col][a];
     if i<>j then row[(i-1)*m+col]:=B[j][col][a];fi;
    od;
    Add(mat,row);
   od;
  od;
 od;
 n:=NullspaceMat(TransposedMat(mat));
 diag:=List(n,x->x{[1..m]}*B[1]);
 Assert(0,ForAll(diag,x->x=z or x=p(1)));
 return Length(n);
end;;
st3:=[0,0,0];;
for m3 in [2..10] do
 for k3 in [1..m3-1] do
  for d3 in [Maximum(k3+1,3)..m3+1] do
   for i3 in [1..3] do
    u3:=List([1..d3],x->Random(GF(2)));
    u3[First([1..d3],x->not x in [1,1+k3])]:=One(GF(2));
    n3:=CheckFlag3(m3,k3,d3,u3,i3);
    st3[1]:=st3[1]+1;
    if d3<m3 then st3[2]:=st3[2]+1;fi;
    if k3>1 then st3[3]:=st3[3]+1;fi;
   od;
  od;
 od;
 Print("m ",m3," cumulative total, repeated, long rank-one tail ",st3,"\n");
od;
