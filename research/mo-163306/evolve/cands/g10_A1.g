# Twist c and both reflections by the central fourth power of [y,x].
# The adjusted action leaves c*k^2 central in the C4-kernel.
Candidate := function()
  local F,a,b,c,x,y,v,k,w,r,q;
  F := FreeGroup(7);
  a:=F.1; b:=F.2; c:=F.3; x:=F.4; y:=F.5; w:=F.6; v:=F.7;
  k:=Comm(y,x);
  r:=[a^4,b^2/(w*v),c^2/k^4,x^2/k^4,y^2/k^4,v^2,w^2,k^8,k^x*k,k^y*k,
      Comm(a,b)/w,Comm(a,c)/v,Comm(b,c),
      Comm(a,x),Comm(b,x),Comm(c,x)/k^4,Comm(a,y)/w,Comm(b,y)/v,Comm(c,y)/k^4];
  Append(r,List([a,b,c,x,y,w],z->Comm(z,v)));
  Append(r,List([a,b,c,x,y],z->Comm(z,w)));
  q:=EpimorphismPGroup(F/r,2,5);
  return Image(q);
end;
