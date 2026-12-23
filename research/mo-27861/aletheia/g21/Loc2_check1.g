LoadPackage("liering");;

ZeroV:=n->List([1..n],x->0);;
EVec:=function(n,k)
  local v;
  v:=ZeroV(n);
  v[k]:=1;
  return v;
end;;

SatoBrackets:=function()
  local B, put, n, R, rel;
  n:=38;
  B:=List([1..n],i->List([1..n],j->ZeroV(n)));
  put:=function(i,j,v)
    local w,k;
    w:=ZeroV(n);
    for k in [1,3..Length(v)-1] do w[v[k+1]]:=v[k]; od;
    B[i][j]:=w;
    B[j][i]:=-w;
  end;
  R:=[
    [1,2, 1,5],[1,3, 1,6],[1,4, 1,7],
    [2,3, 1,7,-1,5],[2,4, 1,8],[3,4, 1,5],
    [1,6, 1,9],[1,7, 1,10],[1,8, 1,11],
    [2,6, 1,10],[2,7, 1,11],[2,8, 1,12],
    [3,6, 1,13],[3,7, 1,14],[3,8, 1,15],
    [4,6, 1,14],[4,7, 1,15],[4,8, 1,16],
    [1,9, 1,17],[1,10, 1,18],[1,11, 1,19],[1,12, 1,20],
    [2,9, 1,18],[2,10, 1,19],[2,11, 1,20],[2,12, 1,21],
    [3,13, 60,34],[3,14, 30,35],[3,15, 20,36],[3,16, 15,37],
    [4,13, 30,35],[4,14, 20,36],[4,15, 15,37],[4,16, 12,38],
    [1,17, 1,22],[1,18, 1,23],[1,19, 1,24],[1,20, 1,25],[1,21, 1,26],
    [2,17, 1,23],[2,18, 1,24],[2,19, 1,25],[2,20, 1,26],[2,21, 1,27],
    [3,17, 1,28],[3,18, 1,29],[3,19, 1,30],[3,20, 1,31],[3,21, 1,32],
    [4,17, 1,29],[4,18, 1,30],[4,19, 1,31],[4,20, 1,32],[4,21, 1,33],
    [6,9,-1,28],[6,10,-1,29],[6,11,-1,30],[6,12,-1,31],
    [7,9,-1,29],[7,10,-1,30],[7,11,-1,31],[7,12,-1,32],
    [8,9,-1,30],[8,10,-1,31],[8,11,-1,32],[8,12,-1,33],
    [1,29, 1,34],[1,30, 1,35],[1,31, 1,36],[1,32, 1,37],[1,33, 1,38],
    [2,28,-5,34],[2,29,-2,35],[2,30,-1,36],
    [2,31,-1/2,37],[2,32,-1/5,38],
    [3,23,-1,34],[3,24,-1,35],[3,25,-1,36],[3,26,-1,37],[3,27,-1,38],
    [4,22, 5,34],[4,23, 2,35],[4,24, 1,36],
    [4,25, 1/2,37],[4,26, 1/5,38],
    [6,18, 2,34],[6,19, 2,35],[6,20, 2,36],
    [6,21, 2,37],[7,17,-4,34],[7,18,-1,35],
    [7,20, 1/2,37],[7,21, 4/5,38],
    [8,17,-4,35],[8,18,-2,36],[8,19,-1,37],[8,20,-2/5,38],
    [9,10,-3,34],[9,11,-3,35],[9,12,-3,36],
    [10,11,-1,36],[10,12,-3/2,37],[11,12,-3/5,38]
  ];
  for rel in R do put(rel[1],rel[2],rel{[3..Length(rel)]}); od;
  return B;
end;;

BrV:=function(B,v,w)
  local n,z,i,j,c;
  n:=Length(v);
  z:=ZeroV(n);
  for i in [1..n] do
    if v[i]<>0 then
      for j in [1..n] do
        c:=v[i]*w[j];
        if c<>0 and B[i][j]<>0*B[i][j] then z:=z+c*B[i][j]; fi;
      od;
    fi;
  od;
  return z;
end;;

ExtendDerivation:=function(B,im1234)
  local D, def, q, k,a,b;
  D:=List([1..38],i->ZeroV(38));
  D{[1..4]}:=im1234;
  def:=[
    [5,1,2],[6,1,3],[7,1,4],[8,2,4],
    [9,1,6],[10,1,7],[11,1,8],[12,2,8],
    [13,3,6],[14,3,7],[15,3,8],[16,4,8],
    [17,1,9],[18,1,10],[19,1,11],[20,1,12],[21,2,12],
    [22,1,17],[23,1,18],[24,1,19],[25,1,20],[26,1,21],[27,2,21],
    [28,3,17],[29,3,18],[30,3,19],[31,3,20],[32,3,21],[33,4,21],
    [34,1,29],[35,1,30],[36,1,31],[37,1,32],[38,1,33]
  ];
  for q in def do
    k:=q[1]; a:=q[2]; b:=q[3];
    D[k]:=BrV(B,D[a],EVec(38,b))+BrV(B,EVec(38,a),D[b]);
  od;
  return D;
end;;

SatoMatrix:=function()
  local B,D0,D1,D2,M,i,j,v;
  B:=SatoBrackets();
  D0:=ExtendDerivation(B,[
    EVec(38,1),-EVec(38,2),EVec(38,3),-EVec(38,4)]);
  D1:=ExtendDerivation(B,[
    EVec(38,2),ZeroV(38),EVec(38,4),ZeroV(38)]);
  D2:=ExtendDerivation(B,[
    ZeroV(38),EVec(38,1),ZeroV(38),EVec(38,3)]);
  M:=List([1..41],i->List([1..41],j->ZeroV(41)));
  M[1][2]:=-2*EVec(41,2); M[2][1]:=2*EVec(41,2);
  M[1][3]:=2*EVec(41,3); M[3][1]:=-2*EVec(41,3);
  M[2][3]:=-EVec(41,1); M[3][2]:=EVec(41,1);
  for i in [1..38] do
    for j in [1..38] do
      v:=Concatenation(ZeroV(3),B[i][j]);
      M[i+3][j+3]:=v;
    od;
    M[1][i+3]:=Concatenation(ZeroV(3),D0[i]);
    M[i+3][1]:=-M[1][i+3];
    M[2][i+3]:=Concatenation(ZeroV(3),D1[i]);
    M[i+3][2]:=-M[2][i+3];
    M[3][i+3]:=Concatenation(ZeroV(3),D2[i]);
    M[i+3][3]:=-M[3][i+3];
  od;
  return M;
end;;

JacobiCount:=function(M)
  local n,bad,i,j,k,a,b;
  n:=Length(M);
  bad:=0;
  for i in [1..n] do for j in [i..n] do for k in [j..n] do
    a:=BrV(M,EVec(n,i),BrV(M,EVec(n,j),EVec(n,k)));
    b:=BrV(M,BrV(M,EVec(n,i),EVec(n,j)),EVec(n,k))
      +BrV(M,EVec(n,j),BrV(M,EVec(n,i),EVec(n,k)));
    if a<>b then bad:=bad+1; fi;
  od; od; od;
  return bad;
end;;

FiniteSatoLie:=function(p,r)
  local M,T,i,j,v;
  M:=SatoMatrix();
  T:=EmptySCTable(41,0,"antisymmetric");
  for i in [1..41] do for j in [i+1..41] do
    v:=p^2*10*M[i][j] mod p^r;
    v:=Filtered(List([1..41],k->[v[k],k]),x->x[1]<>0);
    if Length(v)>0 then
      v:=Concatenation(List(v,x->[x[1],x[2]]));
      SetEntrySCTable(T,i,j,v);
    fi;
  od; od;
  return LieRingByStructureConstants(List([1..41],i->p^r),T);
end;;

ClassTwoPGroup:=function(p,r)
  local M,F,rels,i,j,k,a,v,w,n,pos;
  M:=SatoMatrix();
  n:=41;
  pos:=function(a,layer) return layer*n+a; end;
  F:=FreeGroup(n*r);
  rels:=[];
  for a in [0..r-1] do for i in [1..n] do
    if a<r-1 then
      Add(rels,F.(pos(i,a))^p/F.(pos(i,a+1)));
    else
      Add(rels,F.(pos(i,a))^p);
    fi;
  od; od;
  for i in [1..n] do for j in [i+1..n] do
    v:=(-p^2*10*M[i][j]) mod p^r;
    if v<>ZeroV(n) then
      w:=F.(pos(j,0))*Product(Concatenation(
        List([0..r-1],a->List([1..n],k->
          F.(pos(k,a))^((QuoInt(v[k],p^a)) mod p)))));
      Add(rels,F.(pos(j,0))^F.(pos(i,0))/w);
    fi;
  od; od;
  return PcGroupFpGroupNC(F/rels);
end;;

if not IsBound(LOC2_LIBRARY_MODE) then
  B0:=SatoBrackets();;
  M:=SatoMatrix();;
  Print("N JACOBI ",JacobiCount(B0)," SATO JACOBI ",JacobiCount(M),"\n");
  for p in [3,5] do
    if p=3 then r:=3; else r:=4; fi;
    L:=FiniteSatoLie(p,r);
    P:=ClassTwoPGroup(p,r);
    Print("p=",p," r=",r," P order exp=",LogInt(Size(P),p),
          " gens=",Length(Pcgs(P)),
          " abelian?",IsAbelian(P),"\n");
  od;
  Print("CHECK 1 END\n");
fi;
