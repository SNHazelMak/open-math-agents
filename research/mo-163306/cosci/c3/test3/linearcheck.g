SizeScreen([4000,24]);;
F:=GF(2);;
sp:=AsList(F^3);;
z:=Zero(sp[1]);;
counts:=[0,0,0];;
# In the V case the N columns on c,d,e are zero, (0,l,h) and (l,f,g).
for row in Cartesian(sp,sp,sp,sp) do
 l:=row[1]; h:=row[2]; f:=row[3]; g:=row[4];
 counts[1]:=counts[1]+1;
 if RankMat([Concatenation(z,l,h),Concatenation(l,f,g)])=1 and RankMat(row)=2 then
  counts[2]:=counts[2]+1;
  Assert(0,IsZero(l) and IsZero(h) and RankMat([f,g])=2);
 fi;
 if RankMat([Concatenation(z,l,h),Concatenation(l,f,g)])=2 and IsZero(l) then
  counts[3]:=counts[3]+1;
  Assert(0,not IsZero(h));
 fi;
od;
Print("third-column cases (all, V, b-line with c killed): ",counts,"\n");
# Fixed/moving splitting and the square formula; check all equivariant quadratic maps
# with output module the direct sum of a fixed line and a moving plane.
s:=[[1,0,0],[0,0,1],[0,1,1]]*One(F);;
fixed:=Filtered(sp,v->v*s=v);; moving:=Filtered(sp,v->IsZero(v+v*s+v*s^2));;
qx:=z;; k:=z;; u:=z;;
counts:=[0,0,0];;
for row in Cartesian(sp,fixed,moving,fixed) do
 qx:=row[1]; k:=row[2]; u:=row[3]; p2:=row[4];
 if qx+qx*s+k<>qx*s^2 then continue;fi;
 counts[1]:=counts[1]+1;
 if qx+p2+u=z then
  counts[2]:=counts[2]+1;
  Assert(0,k=p2 and ForAll([0,1,2],i->qx*s^i=k+u*s^i));
 fi;
od;
# The moving bilinear map [[t,v],w] detects nonzero [[x,y],t].
for row in Cartesian(sp,sp,sp,sp) do
 if row[1]*s<>row[4] or row[2]*s<>row[3]+row[4] or row[3]*s<>row[2]+row[4] or row[4]*s<>Sum(row) then continue;fi;
 if row[2]=row[3] then continue;fi;
 counts[3]:=counts[3]+1;
 Assert(0,RankMat([Concatenation(row[1],row[3]),Concatenation(row[2],row[4])])=2);
od;
Print("quadratic maps and offsets, with exterior root, equivariant nonsymmetric bilinear cases: ",counts,"\n");
QUIT;
