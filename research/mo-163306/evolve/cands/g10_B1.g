# Class-four amalgam: lift y to order four with an independent central square.
# The isomorphism N -> M sends (a,x,y,v) to (b,x*b,y,c).
# Both kernels have order 1024 and derived subgroup of order 16.
Candidate := function()
  local F,a,b,c,x,y,v,k,w,r,q;
  F := FreeGroup(7);
  a:=F.1; b:=F.2; c:=F.3; x:=F.4; y:=F.5; w:=F.6; v:=F.7;
  k:=Comm(y,x);
  r:=[a^4,b^2/(w*v),c^2,x^2/w,y^4,v^2,w^2,k^8,k^x*k,k^y*k,
      Comm(a,b)/w,Comm(a,c)/v,Comm(b,c),
      Comm(a,x),Comm(b,x),Comm(c,x),Comm(a,y)/w,Comm(b,y)/v,Comm(c,y)];
  Append(r,List([a,b,c,x,y,w],z->Comm(z,v)));
  Append(r,List([a,b,c,x,y],z->Comm(z,w)));
  q:=EpimorphismPGroup(F/r,2,5);
  return Image(q);
end;
