# In the isomorphism N -> M take a -> b, y -> y*b, x -> x, v -> c.
# Attach both b and y to the same square, with a skew commutator on b.
Candidate := function()
  local F,a,b,c,x,y,v,k,w,r,q;
  F := FreeGroup(7);
  a:=F.1; b:=F.2; c:=F.3; x:=F.4; y:=F.5; w:=F.6; v:=F.7;
  k:=Comm(y,x);
  r:=[a^4,b^2/w,c^2,x^2,y^2/w,v^2,w^2,k^8,k^x*k,k^y*k,
      Comm(a,b)/(w*v),Comm(a,c)/v,Comm(b,c),
      Comm(a,x),Comm(b,x),Comm(c,x),Comm(a,y)/w,Comm(b,y)/v,Comm(c,y)];
  Append(r,List([a,b,c,x,y,w],z->Comm(z,v)));
  Append(r,List([a,b,c,x,y],z->Comm(z,w)));
  q:=EpimorphismPGroup(F/r,2,5);
  return Image(q);
end;
