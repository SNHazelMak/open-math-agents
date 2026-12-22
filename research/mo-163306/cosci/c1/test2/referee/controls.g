SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("cosci/c1/test2/lib.g");;
Read("evolve/cands/g9_A1.g");;
RefNine:=function(P)
  local marks,gs,blocks,m,G,H;
  marks:=Filtered(Case2Marks(P),x->IdGroup(x[1])=IdGroup(x[2]) and not IsAbelian(x[2]));
  gs:=Set(marks,x->x[3]);
  blocks:=List(gs,G->[EvIso(G[1],G[3]),Size(Omega(G[1],2,1)),Size(Omega(G[2],2,1)),Size(Omega(G[3],2,1))]);
  Print("g9 marks ",Length(marks)," distinct G lists ",Length(gs)," [iso13,omega] ",Collected(blocks),"\n");
end;;
RefNine(Candidate());;
RefEleven:=function()
  local F,a,b,c,x,y,k,r,s,p,P,N,M,G,H;
  F:=FreeGroup(5);
  a:=F.1; b:=F.2; c:=F.3; x:=F.4; y:=F.5; k:=Comm(y,x);
  r:=[a^8,b^8,c^4,x^2,y^2,k^4,k^x*k,k^y*k,
      Comm(a,b)/a^4,Comm(a,c)/b^4,Comm(b,c),
      Comm(x,a),Comm(x,b),Comm(x,c),Comm(y,a)/k^2,Comm(y,b)/k^2,Comm(y,c)];
  for s in [a,b,c,x,y] do
    Append(r,List([a^2,b^2,c^2],z->Comm(z,s)));
  od;
  p:=EpimorphismPGroup(F/r,2,4); P:=Image(p);
  a:=Image(p,Source(p).1); b:=Image(p,Source(p).2); c:=Image(p,Source(p).3);
  x:=Image(p,Source(p).4); y:=Image(p,Source(p).5);
  M:=Group(b,c,a^4,x,y); N:=Group(a,b^2,c^2,x,y);
  G:=List([b,c,b*c],u->ClosureGroup(N,u));
  H:=List(G,g->Intersection(M,g));
  Print("g11 ",Size(P)," quotients ",AbelianInvariants(P/M)," ",AbelianInvariants(P/N)," MN ",Size(ClosureGroup(M,N)),
    " hom iso ",IsBijective(GroupHomomorphismByImages(N,M,[a,b^2,c^2,x,y],[b,c,a^4,x,y])),"\n");
  Print("g11 Gab ",List(G,AbelianInvariants)," Hab ",List(H,AbelianInvariants),
    " transfer ",List([1..3],i->TrT(G[i],H[i])),"\n");
end;;
RefEleven();;
QUIT;
