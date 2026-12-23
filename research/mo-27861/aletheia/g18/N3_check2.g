Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
SizeScreen([160,100]);
Print("GAP ",GAPInfo.Version,"\n");
N3rk:=G->Length(AbelianInvariants(G));
N3rel:=function(X,U,A)
  local h,B;
  h:=NaturalHomomorphismByNormalSubgroup(X,U);
  B:=Stabilizer(A,U,function(L,a) return Image(a,L); end);
  return Kernel(ActionHomomorphism(B,AsList(Image(h)),
    function(q,a) return Image(h,Image(a,PreImagesRepresentative(h,q))); end));
end;
N3local:=function(P,N,A,iso,p)
  local pi,Q,R,Y,V,B,d,r,C,S,D,F,L,aq,dp,inV,del,E,eg,i,z,gen,ims,aut,
        s,b,t,m,g,M,H,ops,v2,cost,rr,j,idx,newrank,second,newdims,chk;
  pi:=NaturalHomomorphismByNormalSubgroup(P,N); Q:=Image(pi);
  R:=N3rel(P,N,A);
  if p^LogInt(Size(R),p)<>Size(R) then return [1,0,0,0,0,0,0,0]; fi;
  d:=N3rk(Q); D:=N3rk(P); C:=Intersection(Centre(P),N); r:=N3rk(C);
  F:=FrattiniSubgroup(P); S:=Intersection(Omega(C,p,1),F); s:=N3rk(S);
  if r>s+1 or (D=d and s<>r) then Error("source socle"); fi;
  aq:=IsomorphismPermGroup(Q);
  dp:=DirectProduct(Image(aq),Image(iso));
  inV:=a->Image(Embedding(dp,2),Image(iso,a));
  del:=x->Image(Embedding(dp,1),Image(aq,Image(pi,x)))*inV(ConjugatorAutomorphism(P,x));
  gen:=MinimalGeneratingSet(P);
  V:=Group(List(GeneratorsOfGroup(R),inV),());
  L:=Group(List(gen,del),());
  Y:=ClosureGroup(L,V);
  if Size(Y)<>Size(Q)*Size(R) or Size(L)*Size(C)<>Size(P) or not IsNormal(Y,V) then Error("successor"); fi;
  B:=Intersection(V,Centre(Y)); b:=N3rk(B);
  if b<d then Error("centre rank"); fi;
  eg:=[];
  for i in [1..D] do for z in GeneratorsOfGroup(S) do
    ims:=ShallowCopy(gen); ims[i]:=ims[i]*z;
    aut:=GroupHomomorphismByImages(P,P,gen,ims);
    if aut=fail or not IsBijective(aut) or not aut in R then Error("not a relative shift"); fi;
    Add(eg,inV(aut));
  od; od;
  E:=Group(eg,()); m:=D*s;
  if Size(E)<>p^m or not IsElementaryAbelian(E) or not IsNormal(Y,E) or
      not IsSubgroup(Centralizer(Y,E),L) then Error("shift subgroup"); fi;
  H:=Centralizer(V,E); g:=LogInt(Index(V,H),p);
  t:=N3rk(Intersection(E,B));
  if m>t*p^g or t>b then Error("fixed-space bound"); fi;
  ops:=NaturalHomomorphismByNormalSubgroup(Y,B);
  M:=Intersection(Centre(V),PreImage(ops,Centre(Image(ops))));
  idx:=Index(V,M);
  if Intersection(E,M)<>Intersection(E,B) or idx<p^(m-t+g) or not IsSubgroup(H,M) then Error("M bound"); fi;
  if b<2*d and r>=d then
    if N3rk(Y)<d+1 or N3rk(Intersection(Omega(B,p,1),DerivedSubgroup(Y)))<d then Error("small rank"); fi;
  fi;
  newrank:=N3rk(Intersection(Omega(B,p,1),FrattiniSubgroup(Y)));
  newdims:=newrank*N3rk(Y);
  # If b-newrank >= 2 the next relative group is NOT a p-group.
  if r>=d and b<=newrank+1 and newdims<d*(d+1) then Error("successor dimension"); fi;
  v2:=Intersection(V,PreImage(ops,Centre(Image(ops))));
  cost:=Maximum(p^(d*b)*idx,p^newdims*Index(V,v2));
  second:=0;
  if Size(Y)<=64 then
    j:=IsomorphismPcGroup(Y);
    rr:=N3rel(Image(j),Image(j,V),AutomorphismGroup(Image(j)));
    if Size(rr)<cost then Error("second successor"); fi;
    if b>=newrank+2 and Size(rr)=p^LogInt(Size(rr),p) then Error("split plane"); fi;
    second:=1;
  fi;
  chk:=function(x) if x then return 1; else return 0; fi; end;
  return [1,1,chk(m>0),chk(g>0),chk(r>=d),chk(r>=d and b<2*d),chk(m>=6 and g>0),second];
end;
N3run:=function()
  local n,i,P,N,A,iso,p,ids,stats,tot,Q;
  tot:=[0,0,0,0,0,0,0,0];
  Print("[eligible, p-successor, E nontrivial, H nontrivial, r>=d, r>=d and b<2d, m>=6 and g>0, second checked]\n");
  for n in [16,32,81,64,243,128] do
    stats:=[0,0,0,0,0,0,0,0]; p:=SmallestPrimeDivisor(n);
    ids:=[1..NrSmallGroups(n)];
    if n=128 then ids:=[1..80]; fi;
    for i in ids do
      P:=SmallGroup(n,i); A:=fail;
      for N in NormalSubgroups(P) do
        if IsTrivial(N) or IsAbelian(P/N) then continue; fi;
        if n>=64 and N3rk(Intersection(Centre(P),N))<2 then continue; fi;
        if A=fail then A:=AutomorphismGroup(P); iso:=IsomorphismPermGroup(A); fi;
        stats:=stats+N3local(P,N,A,iso,p);
      od;
    od;
    Print(n," ",stats,"\n"); tot:=tot+stats;
  od;
  Print("total ",tot,"\n");
  if Minimum(tot)=0 then Error("missing check"); fi;
end;
N3run();
Print("N3 CHECK2 PASS\n");
QUIT_GAP(0);
