SizeScreen([4000,24]);;
Pencils:=function()
  local V,a,b,c,r,s,x,y,t,up,down,n,m,ct,w,vals,tri;
  V:=Elements(GF(2)^2);
  up:=function(u,v,p,q)
    local A;
    A:=NullMat(4,4,GF(2));
    A[1][2]:=p; A[3][4]:=q;
    A[1]{[3,4]}:=u; A[2]{[3,4]}:=v;
    return RankMat(A+TransposedMat(A));
  end;
  vals:=Elements(GF(2)); ct:=[0,0,0]; tri:=0;
  for a in V do for b in V do for c in V do
    if b=Zero(b) then continue; fi;
    n:=0;
    for r in vals do for s in vals do for t in vals do
      if up(r*a,r*c+s*b,t,Zero(t))=4 then n:=n+1; fi;
    od; od; od;
    m:=0;
    for s in vals do for x in V do
      if up(x,s*b,Zero(s),Zero(s))=4 then m:=m+1; fi;
    od; od;
    if m<>2 then Error("M count"); fi;
    ct[1+n/2]:=ct[1+n/2]+1;
    if n=m then
      if RankMat([a,b])<>2 then Error("dependent"); fi;
      for t in vals do
        if not ForAny(vals,s->up(a,c+s*b,Zero(t),t)=4) then Error("centralizer form"); fi;
      od;
      tri:=tri+1;
    fi;
  od; od; od;
  Print("N pencil counts (0,2,4)=",ct," matches=",tri," all yield rank 4 on M-centralizer\nDONE review2_pencils.g\n");
end;;
Pencils();
CheckInversions:=function()
  local W,p,q,k,v,d,w,a,l,values,n,z,b,zero;
  W:=Filtered(Elements(GF(2)^2),x->not IsZero(x));
  zero:=Zero(GF(2)); n:=0; z:=0;
  for a in W do
    for k in Elements(GF(2)^2) do
      if ForAny(W,v->(a*v)*(One(GF(2))+k*v)<>zero) then continue; fi;
      for w in PermutationsList(W) do
        if ForAny([1..3],i->w[i]=W[i]) then continue; fi;
        for l in Elements(GF(2)^2) do
          n:=n+1;
          if ForAll([1..3],i->(a*w[i])*(One(GF(2))+k*W[i])=l*W[i]) then
            z:=z+1;
          fi;
        od;
      od;
    od;
  od;
  if z<>0 or n<>24 then Error("inversion check"); fi;
  Print("cyclic case inversion patterns=",n," surviving=",z,"\nDONE inversions\n");
end;;
CheckInversions();
QUIT;
