Read(Concatenation(INPUT_FILENAME(){[1..Length(INPUT_FILENAME())-Length("chain.g")]}, "build.g"));
Chain8:=function(m,k)
  local B,I,C,h,D,x,y,u,w,d,g,a,b,t,e,o;
  B:=AbelianGroup([m,k,k,2]); g:=GeneratorsOfGroup(B);
  I:=GroupHomomorphismByImages(B,B,g,List(g,Inverse));
  C:=CyclicGroup(2);
  h:=GroupHomomorphismByImages(C,Group(I),GeneratorsOfGroup(C),[I]);
  D:=SemidirectProduct(C,h,B);
  x:=Image(Embedding(D,1),GeneratorsOfGroup(C)[1]);
  g:=List(g,v->Image(Embedding(D,2),v));
  y:=g[1]; u:=g[2]; w:=g[3]; d:=g[4];
  if List(g,Order)<>[m,k,k,2] then Error("basis"); fi;
  g:=Concatenation([x],g);
  a:=[x*y,y*d,u,w,d];
  b:=[x*u,y,u^-1,u^2*w^-1,d];
  t:=[x,y,w,(u*w)^-1,d];
  e:=AsList(D); o:=v->Position(e,v);
  return BuildOn8(D,g,[List(a,o),List(b,o),List(t,o),o(d)]);
end;;
