SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# M/D and N/D both elementary for these positive controls: nothing assumes
# the impossible combination of a full chain with a cyclic N/D of order 4.
O5Chain := function(k)
  local P,E,v,Y,base,A,D,H,M,N,f,F,X,F1,X1,i,oldX,oldF,sq,im;
  P:=DirectProduct(DihedralGroup(IsPcGroup,8),ElementaryAbelianGroup(IsPcGroup,2^(2*k+6)));
  E:=Embedding(P,2); Y:=Image(Embedding(P,1)); base:=GeneratorsOfGroup(Y);
  v:=List(GeneratorsOfGroup(Source(E)),x->Image(E,x));
  A:=Subgroup(P,Concatenation([v[1]],v{[4..2*k+3]}));
  D:=ClosureGroup(ClosureGroup(A,Y),v[2*k+4]);
  H:=ClosureGroup(A,Group(v[2],v[3]));
  M:=ClosureGroup(D,H);
  N:=Subgroup(P,Concatenation(base,[v[1]],v{[4..2*k+6]}));
  f:=GroupHomomorphismByImages(M,N,Concatenation(base,v{[1..2*k+4]}),
                          Concatenation(base,[v[1]],v{[4..2*k+6]}));
  Assert(0,f<>fail and IsBijective(f));
  Assert(0,Index(Image(f,H),Intersection(Image(f,H),D))=2);
  X:=M; F:=H; i:=0;
  while true do
    F1:=Intersection(A,Image(f,F)); X1:=Intersection(D,Image(f,X));
    Assert(0,Intersection(H,X1)=F1 and Index(X,X1)<=4);
    Assert(0,IsSubset(F1,CommutatorSubgroup(X1,F)) and IsSubset(F1,FrattiniSubgroup(F)));
    if F1=F then break; fi;
    Assert(0,Index(F,F1)=4 and Index(X,X1)=4 and ClosureGroup(X1,A)=D);
    oldX:=X; oldF:=F; X:=X1; F:=F1; i:=i+1;
  od;
  Assert(0,i=k+1 and Image(f,F)=F);
  Assert(0,Intersection(oldX,PreImage(f,A))=F and ClosureGroup(Image(f,oldX),A)=N);
  Assert(0,ClosureGroup(X,oldF)=oldX and Intersection(X,oldF)=F);
  sq:=L->Set(Elements(L),z->z^2);
  im:=ClosureGroup(Image(f,X),A);
  Assert(0,Size(sq(N/A))=Size(sq(im/A)) and Size(sq(im/A))=Size(sq(D/A)));
  Print("terminal index ",i,", square count ",Size(sq(N/A)),"\n");
end;;
for o5k in [0..4] do O5Chain(o5k); od;
QUIT;
