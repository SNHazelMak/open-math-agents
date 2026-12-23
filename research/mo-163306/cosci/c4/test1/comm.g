Read("cosci/c4/test1/lib.g");;
Comm4:=function(X,D)
 local p,c,d,H,K,C,S,q,l;
 p:=Polar4(X);c:=CD4(p,X);d:=CD4(p,D);
 H:=Sub4(p,c.H);K:=Sub4(p,c.K);C:=Sub4(p,d.K);S:=Soc2(D);
 Assert(0,c.m=d.m and ClosureGroup(D,H)=X and ClosureGroup(K,S)=C);
 Assert(0,CommutatorSubgroup(K,X)=CommutatorSubgroup(C,D));
 Print("comm control ",Size(X)," quotient ",AbelianInvariants(X/D)," [K_X,X] size ",Size(CommutatorSubgroup(K,X)),"\n");
end;;
CommRun4:=function()
 local X,D,V,C,t,a,b,f,g,u,i,P,Q;
 X:=Image(IsomorphismPcGroup(SylowSubgroup(GL(3,4),2)));
 D:=First(AllSubgroups(X),A->Size(A)=16 and IsElementaryAbelian(A));
 V:=ElementaryAbelianGroup(IsPcGroup,8);C:=CyclicGroup(IsPcGroup,4);
 a:=MinimalGeneratingSet(V);t:=GroupHomomorphismByImages(V,V,a,[a[1]*a[2],a[2]*a[3],a[3]]);
 f:=GroupHomomorphismByImages(C,Group(t),MinimalGeneratingSet(C),[t]);g:=SemidirectProduct(C,f,V);
 for u in [[X,D],[g,Image(Embedding(g,2))]] do
  Comm4(u[1],u[2]);
  for i in [4,8,16] do
   P:=DirectProduct(u[1],DihedralGroup(IsPcGroup,i));
   Q:=ClosureGroup(Image(Embedding(P,1),u[2]),Image(Embedding(P,2)));
   Comm4(P,Q);
  od;
 od;
end;;
CommRun4();
