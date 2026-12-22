# Test the extra "kernel class" assertion in draft_2, lines 216-217.
SizeScreen([4000,24]);; LoadPackage("smallgrp");;
testClasses:=function(G,a,b,u,alpha)
  local gens,cy,c,M,N,ph,s,D,ms,ks,planes,t;
  gens:=[a,b,u]; cy:=CyclicGroup(4); c:=MinimalGeneratingSet(cy)[1];
  M:=Kernel(GroupHomomorphismByImages(G,cy,gens,[c^alpha,One(cy),c]));
  ph:=FrattiniSubgroup(G); N:=ClosureGroup(ph,u); D:=Intersection(N,M);
  ms:=Filtered(NormalSubgroups(G),X->Index(G,X)=4 and IsCyclic(G/X) and ClosureGroup(X,N)=G);
  ks:=Set(ms,X->ClosureGroup(ph,X));
  planes:=Filtered(MaximalSubgroups(G),X->not IsSubset(X,N));
  for s in [GroupHomomorphismByImages(G,G,gens,[b,(a*b)^-1,u]),
            GroupHomomorphismByImages(G,G,gens,[b,(a*b)^-1,u^-1])] do
    if not IsBijective(s) or Image(s,N)<>N or Image(s,ClosureGroup(N,a))<>ClosureGroup(N,b)
       or Image(s,ClosureGroup(N,b))<>ClosureGroup(N,a*b) then Error("not cycling"); fi;
    Print(IdGroup(G)," alpha=",alpha," ord=",Order(s)," Dfix=",Image(s,D)=D,
          " planes=",Length(planes)," liftable=",Length(ks),
          " fixed liftable=",Number(ks,X->Image(s,X)=X),"\n");
  od;
  if alpha=1 then
    t:=GroupHomomorphismByImages(G,G,[a*u^-1,b,u],[b,(a*u^-1*b)^-1,u]);
    Print("Second cycling map fixing D and M: ",IsBijective(t) and Image(t,D)=D
          and Image(t,M)=M and Image(t,N)=N and Image(t,ClosureGroup(N,a))=ClosureGroup(N,b)
          and Image(t,ClosureGroup(N,b))=ClosureGroup(N,a*b),"\n");
  fi;
end;;
G:=AbelianGroup([2,2,4]);; testClasses(G,G.1,G.2,G.3,2);
G:=DirectProduct(QuaternionGroup(8),CyclicGroup(4));;
g:=MinimalGeneratingSet(Source(Embedding(G,1)));;
testClasses(G,Image(Embedding(G,1),g[1]),Image(Embedding(G,1),g[2]),
    Image(Embedding(G,2),MinimalGeneratingSet(Source(Embedding(G,2)))[1]),2);
G:=AbelianGroup([4,4,4]);; testClasses(G,G.1,G.2,G.3,1);
QUIT;
