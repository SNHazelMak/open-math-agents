Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g21/Lnd2_vlib.g");
Shear := function(p,did,m,choice)
  local D,Cy,N,iD,iC,dg,t,tg,gens,a1,a2,innset,V,A,ok;
  D:=SmallGroup(p^3,did); Cy:=CyclicGroup(p^m); N:=DirectProduct(D,Cy);
  iD:=Embedding(N,1); iC:=Embedding(N,2);
  if choice=1 then dg:=MinimalGeneratingSet(D); else dg:=Pcgs(D){[1,2]}; fi;
  t:=Image(iC,GeneratorsOfGroup(Cy)[1]); tg:=t^(p^(m-1));
  gens:=[Image(iD,dg[1]),Image(iD,dg[2]),t];
  a1:=GroupHomomorphismByImages(N,N,gens,[gens[1]*tg,gens[2],t]);
  a2:=GroupHomomorphismByImages(N,N,gens,[gens[1],gens[2]*tg,t]);
  A:=Group(a1,a2);
  return rec(N:=N,a1:=a1,a2:=a2,dg:=dg);
end;
AdmCheck := function(N,a1,a2)
  local els,V,n,a,b,d,inner;
  V:=Group(a1,a2); if Size(V)<>Size(N)/Size(N)*Order(a1)^2 then return "notCp2"; fi;
  els:=Filtered(AsList(V),a->a<>One(V));
  if not ForAll(els,a->ForAll(GeneratorsOfGroup(Centre(N)),z->Image(a,z)=z)) then return "centre"; fi;
  # inner test: a inner iff exists n with conj = a ; test on generators
  for a in els do
    if ForAny(AsList(N),n->ForAll(GeneratorsOfGroup(N),g->g^n=Image(a,g))) then return "inner"; fi;
  od;
  for a in els do for b in els do for n in GeneratorsOfGroup(N) do
    d:=n^-1*Image(a,n); if not d in Centre(N) or Image(b,d)<>d then return "dbl"; fi; od; od; od;
  return "ok";
end;
for p in [2,3] do
  if p=2 then did:=3; ms:=[1..7]; qs:=[[8,3],[8,4],[16,3]]; else did:=4; ms:=[1..4]; qs:=[[27,3],[27,4]]; fi;
  for choice in [1,2] do
  for m in ms do
    sh:=Shear(p,did,m,choice);
    adm:=AdmCheck(sh.N,sh.a1,sh.a2);
    for qid in qs do
      Q:=SmallGroup(qid[1],qid[2]);
      if p=2 and m>5 and choice=2 then continue; fi;
      c:=VCover(Q,sh.a1,sh.a2,sh.N); r:=VRel(c.P,c.K);
      Print("p=",p," choice=",choice," dgOrders=",List(sh.dg,Order)," m=",m," Q=",qid," adm=",adm," |N|=",Size(sh.N)," |R|=",r,
        " ppower=",IsPrimePowerInt(r) and r mod p=0," gain=",LogInt(r,p)-LogInt(Size(sh.N),p),"\n");
    od;
  od; od;
od;
QUIT_GAP(0);
