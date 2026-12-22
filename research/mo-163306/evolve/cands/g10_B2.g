# Lift b^4 and a^4 to independent central involutions and give c order four.
# M=<b,c,x,y,a^4> maps to N=<a,b^2,x,y,c^2> in the indicated order.
# All three overgroups have the same involutions and Omega_1 of order 128.
Candidate:=function()
  local F,a,b,c,x,y,k,r,s,q;
  F:=FreeGroup(5);
  a:=F.1; b:=F.2; c:=F.3; x:=F.4; y:=F.5;
  k:=Comm(y,x);
  r:=[a^8,b^8,c^4,x^2,y^2,k^4,k^x*k,k^y*k,
      Comm(a,b)/a^4,Comm(a,c)/b^4,Comm(b,c),
      Comm(a,x),Comm(b,x),Comm(c,x),
      Comm(a,y)/a^4,Comm(b,y)/b^4,Comm(c,y)];
  for s in [a,b,c,x,y] do
    Append(r,List([a^2,b^2,c^2],z->Comm(z,s)));
  od;
  q:=EpimorphismPGroup(F/r,2,5);
  return Image(q);
end;
