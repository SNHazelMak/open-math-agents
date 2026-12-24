SizeScreen([4000,24]);;
# Binary coordinate controls for section 6. Model z_i by a cyclic
# coordinate shift; impose arbitrary higher superdiagonals on the k's.
O2NilArray:=function()
 local l,d,n,V,Zs,D,i,j,a,r,b,u,k,y,t,M,h,eq,need,row,mat,sol,
       ans,project,zero,positive,negative,tests,flags,mode,v,delta;
 positive:=0;negative:=0;tests:=0;flags:=0;
 for l in [3..7] do
  for mode in [0,1] do
   d:=2*l-1+mode;n:=2*l;
   Zs:=IdentityMat(d,GF(2));zero:=0*Zs[1];
   V:=Tuples([0,1],l);
   for a in [1..6] do
    D:=List([1..l],i->NullMat(n,d,GF(2)));
    for i in [1..l] do
     D[i][2*i-1]:=Zs[i+1];D[i][2*i]:=Zs[i+2];
     if i<l then D[i+1][2*i]:=Zs[1+((l+1+i) mod d)];fi;
     if a>1 then
      for j in [i+2..l] do
       D[j][2*i]:=Random(GF(2)^d);
      od;
     fi;
    od;
    for i in [1..l] do
     for v in V do
      M:=Sum([1..l],j->v[j]*D[j]);
      r:=RankMat(M{[2*i-1..n]});
      Assert(0,(r<=2)=ForAll([i+1..l],j->v[j]=0));
      flags:=flags+1;
     od;
    od;
    # Solve all array equations, not just sampled e_i.
    project:=function(e)
     local i,j,r,v;
     r:=[];
     for i in [1..l-1] do
      Append(r,e[i]*D[i]);
      for j in [i+1..l] do
       v:=e[i]*D[j]+e[j]*D[i];
       if j=l then v[1]:=Zero(GF(2));fi;
       Append(r,v);
      od;
     od;
     return r;
    end;
    mat:=List(IdentityMat(l*n,GF(2)),x->project(List([1..l],j->x{[1+(j-1)*n..j*n]})));
    need:=0*mat[1];need[Length(need)-2*d+1]:=Z(2);
    sol:=SolutionMat(mat,need);
    if sol=fail then negative:=negative+1;continue;fi;
    positive:=positive+1;Assert(0,mode=0);
    for y in Concatenation([sol],NullspaceMat(mat)) do
     b:=y{[1+(l-1)*n..l*n]}*D[l];
     Assert(0,ForAll(Difference([1..d],[1,2,l+1,l+2]),j->IsZero(b[j])));
     tests:=tests+1;
    od;
   od;
  od;
 od;
 Assert(0,positive>=5 and negative>=30);
 Print("nil array: soluble, insoluble, affine basis checks, rank tests ",
       [positive,negative,tests,flags],"\n");
end;;
O2NilArray();

# Shift modules with rank-two flags that can jump several levels.
# Rows are action inputs and vectors are central outputs.
O2Flags:=function()
 local l,k,u,d,n,z,h,D,i,j,t,m,tests,jumps,v,qual,e,recorded,
       expected,old,a,b,c,band,s,row,mat;
 tests:=0;jumps:=0;band:=0;
 for l in [2..7] do
  for k in [2..l] do
   n:=2*l;d:=l+k+2;z:=IdentityMat(d,GF(2));
   for u in [1..l] do
    h:=List([1..l],i->0*z[1]);
    h[u]:=z[1];
    D:=List([1..l],i->NullMat(n,d,GF(2)));
    for i in [1..l] do
     D[i][2*i-1]:=z[i+1];D[i][2*i]:=z[i+k+1];
     for j in [1..i-1] do
      D[i][2*j]:=Permuted(h[i-j],(PermList(Concatenation([2..d],[1])))^j);
     od;
    od;
    recorded:=[];old:=0;
    while old<l do
     qual:=[];e:=old;
     for v in Tuples([0,1],l) do
      if IsZero(v) then continue;fi;
      m:=Sum([1..l],j->v[j]*D[j]){[2*old+1..n]};
      if RankMat(m)<=2 then
       Add(qual,v*Z(2)); Append(recorded,m);
       e:=Maximum(e,Maximum(Positions(v,1)));
      fi;
     od;
     Assert(0,e>old and RankMat(qual)=e);
     if e>old+1 then jumps:=jumps+1;fi;
     old:=e;
    od;
    expected:=z{Union([2..l+1],[k+2..k+l+1])};
    Assert(0,RankMat(recorded)=Length(expected) and
       RankMat(Concatenation(recorded,expected))=Length(expected));
    tests:=tests+1;
   od;
   # An independent marker for a noncentral d_i outside the
   # shifted colour span. Check the first mixed column obstruction.
   if k=l or l>2*k then continue;fi;
   for i in [1..l-k] do
    j:=i+k;
    for a in [1..5] do
     h:=List([1..i],s->Random(GF(2)^(k+l+1)));
     h:=List(h,r->Concatenation(r,[Zero(GF(2))]));
     h[i][d]:=Z(2);
     mat:=[];
     for t in [1..i] do
      for b in [1,2] do
       row:=[];
       for s in [1..i] do
        c:=0*z[1];
        if s=t then c:=z[i+t+1+(b-1)*k];
        elif s>t and b=2 then c:=h[s-t];fi;
        Append(row,c);
       od;
       Add(mat,row);
      od;
     od;
     for s in [1..i] do
      for t in [j+1,j+k+1] do
       row:=0*mat[1];row[(s-1)*d+t]:=Z(2);Add(mat,row);
      od;
     od;
     Assert(0,SolutionMat(mat,Concatenation(h))=fail);
     band:=band+1;
    od;
   od;
  od;
 od;
 Print("rank flags, multilevel jumps, shifted marker controls ",[tests,jumps,band],"\n");
end;;
O2Flags();
QUIT;
