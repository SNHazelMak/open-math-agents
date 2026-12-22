# The common dihedral subgroup has cyclic derived group <k> of order four.
# The twists by k^2 couple it to a and b.  The class-three kernels are
# isomorphic via (a,b^2,c^2,x,y) -> (b,c,a^4,x,y).
Candidate:=function()
  local F,a,b,c,x,y,k,r,s;
  F:=FreeGroup(5);
  a:=F.1; b:=F.2; c:=F.3; x:=F.4; y:=F.5; k:=Comm(y,x);
  r:=[a^8,b^8,c^4,x^2,y^2,k^4,k^x*k,k^y*k,
      Comm(a,b)/a^4,Comm(a,c)/b^4,Comm(b,c),
      Comm(x,a),Comm(x,b),Comm(x,c),Comm(y,a)/k^2,Comm(y,b)/k^2,Comm(y,c)];
  for s in [a,b,c,x,y] do
    Append(r,List([a^2,b^2,c^2],z->Comm(z,s)));
  od;
  return Image(EpimorphismPGroup(F/r,2,4));
end;
