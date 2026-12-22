Candidate := function()
  local F,a,b,c,x,y,w,v,z,k,r,s,q;
  F := FreeGroup(8);
  a:=F.1; b:=F.2; c:=F.3; x:=F.4; y:=F.5; w:=F.6; v:=F.7; z:=F.8;
  s:=GroupHomomorphismByImages(F,F,[a,b,c,x,y,w,v,z],[a,c,(b*c)^-1,x,y,v,(w*v)^-1,z]);
  k:=Comm(y,x);
  r:=[a^4,x^2/z,y^2,z^2,w^2,k^8,k^x*k,k^y*k,b^2/(w*v),Comm(a,b)/w,Comm(b,c),Comm(a,y)/z,Comm(b,y)/v,
      Comm(a,x),Comm(b,x),Comm(w,v)];
  Append(r,List([a,b,c,x,y,w,v],t->Comm(t,z)));
  Append(r,List([a,b,c,x,y],t->Comm(t,w)));
  r:=Concatenation(r,List(r,t->Image(s,t)),List(r,t->Image(s,Image(s,t))));
  q:=EpimorphismPGroup(F/r,2,5);
  return Image(q);
end;
