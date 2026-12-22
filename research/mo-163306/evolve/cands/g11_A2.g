# Lower a,b to order four and transfer the extra fourth power to x.
# The kernels are identified by (b,c,x,y,w,v) -> (a,v*x^2,x,y,a^2*w,w).
# All three Frattini subgroups have type [2,2,2,4,4].
Candidate:=function()
  local F,a,b,c,x,y,k,r,s,q,w,v;
  F:=FreeGroup(7);
  a:=F.1; b:=F.2; c:=F.3; x:=F.4; y:=F.5;
  w:=F.6; v:=F.7;
  k:=Comm(y,x);
  r:=[a^4,b^2/(w*v),c^2/x^4,x^8,y^2/x^4,k^4,k^x*k,k^y*k,w^2,v^2,
      Comm(a,b)/w,Comm(a,c)/v,Comm(b,c),
      Comm(a,x),Comm(b,x),Comm(c,x),
      Comm(a,y)/w,Comm(b,y)/v,Comm(c,y)];
  for s in [a,b,c,x,y,w] do
    Append(r,List([v,w],z->Comm(z,s)));
  od;
  q:=EpimorphismPGroup(F/r,2,5);
  return Image(q);
end;
