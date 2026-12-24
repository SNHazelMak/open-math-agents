# Vector-space check: S=U+W, one extra dimension of I.
# For fixed v and chosen lift e_v, the shift in its square on x is
# (m_v-1)[x,d]; in the odd coset it is (t-1)[x,d] plus a.
SquareTest:=function(r)
 local k,z,S,e,a,w,b,m,t,h,D,di,A,v,i,j,x,n,f,s,count,full;
 k:=2+2*r;S:=GF(2)^k; e:=BasisVectors(Basis(S));
 z:=[e[1],e[2],e[1]+e[2]];
 m:=List([1..3],i->NullMat(k,k,GF(2)));
 t:=NullMat(k,k,GF(2));
 for i in [1..r] do t[2+i]:=e[i];od;
 if r=1 then
  for i in [1..3] do m[i][4]:=z[i];od;
 else
  m[1][5]:=e[1];m[2][6]:=e[1];m[3]:=m[1]+m[2];
 fi;
 count:=0; full:=0;
 for D in Concatenation(List([0..k],j->AsList(Subspaces(S,j)))) do
  A:=AsList(D);
  if not ForAll(BasisVectors(Basis(D)),x->x*t in D and ForAll(m,b->x*b in D)) then continue;fi;
  for a in Set(AsList(S),x->x*t) do
   if a in D then continue;fi;
   n:=Number(A,x->not IsZero(a+x*t));
   f:=List(m,b->Number(A,x->not IsZero(x*b)));
   Assert(0,n=Size(D) and ForAll(f,i->2*i<=Size(D)) and Sum(f)<2*n);
   count:=count+1;
   if Sum(f)>0 then full:=full+1;fi;
  od;
 od;
 Print("r=",r," valid (D-image,a) ",count," positive M square count ",full,"\n");
end;;
SquareTest(1);SquareTest(2);
