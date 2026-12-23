Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
# Theorem check: class<=2 p-groups, p odd; B between P' and Z(P), B<>P, power-pure
# (B meets the SET of p^k-th powers of P exactly in the set of p^k-th powers of B, all k)
# => explicit sigma_lambda (x_i -> x_i^lam, b -> b^(lam^2)) is an automorphism of order p-1.
PowSet := function(G,q) return Set(List(AsList(G),x->x^q)); end;
IsPowerPure := function(P,B,p)
  local k,e;
  e:=LogInt(Exponent(P),p);
  for k in [1..e] do
    if Set(Filtered(PowSet(P,p^k),x->x in B))<>PowSet(B,p^k) then return false; fi;
  od;
  return true;
end;
BuildSigma := function(P,B,p)
  local nat,Q,qs,xs,q,e,x0,y,b,x,N,lam,g,gens,imgs,hom,m,cand;
  nat:=NaturalHomomorphismByNormalSubgroup(P,B); Q:=Image(nat);
  qs:=IndependentGeneratorsOfAbelianGroup(Q); xs:=[];
  for q in qs do
    e:=Order(q); x0:=PreImagesRepresentative(nat,q); y:=x0^e;
    if not y in B then Error("y not in B"); fi;
    cand:=First(AsList(B),b->b^e=y^-1);
    if cand=fail then return "NOLIFT"; fi;
    x:=x0*cand; if Order(x)<>e then Error("lift order"); fi; Add(xs,x);
  od;
  N:=Exponent(P); g:=PrimitiveRootMod(N); lam:=PowerModInt(g,N/p,N);
  if OrderMod(lam,N)<>p-1 then Error("teich"); fi;
  gens:=Concatenation(xs,GeneratorsOfGroup(B));
  imgs:=Concatenation(List(xs,x->x^lam),List(GeneratorsOfGroup(B),b->b^(lam^2)));
  hom:=GroupHomomorphismByImages(P,P,gens,imgs);
  if hom=fail then return "NOTHOM"; fi;
  if not IsBijective(hom) then return "NOTBIJ"; fi;
  if Order(hom)<>p-1 then return Concatenation("ORDER ",String(Order(hom))); fi;
  return "OK";
end;
Run := function(p,n)
  local i,P,D,Z,Bs,B,nat,subs,res,npure,nok,ncl2,nnone,allpure;
  npure:=0; nok:=0; ncl2:=0; nnone:=0;
  for i in [1..NrSmallGroups(p^n)] do
    P:=SmallGroup(p^n,i);
    if NilpotencyClassOfGroup(P)>2 then continue; fi;
    ncl2:=ncl2+1;
    D:=DerivedSubgroup(P); Z:=Centre(P);
    nat:=NaturalHomomorphismByNormalSubgroup(Z,D);
    if Size(Image(nat))<=81 then
      subs:=List(AllSubgroups(Image(nat)),S->PreImage(nat,S));
    else subs:=[D,Z]; fi;
    subs:=Filtered(subs,B->Size(B)<Size(P));
    allpure:=0;
    for B in subs do
      if IsPowerPure(P,B,p) then
        npure:=npure+1; allpure:=allpure+1;
        res:=BuildSigma(P,B,p);
        if res<>"OK" then Print("FAIL ",[p^n,i]," ",res,"\n"); else nok:=nok+1; fi;
      fi;
    od;
    if allpure=0 then nnone:=nnone+1; Print("NOPURE ",[p^n,i]," Z=",AbelianInvariants(Z)," D=",AbelianInvariants(D)," Pab=",AbelianInvariants(P),"\n"); fi;
  od;
  Print("RUN ",p^n," class<=2 groups ",ncl2," pure pairs ",npure," sigma OK ",nok," groups with no pure B tested ",nnone,"\n");
end;
for n in [2..7] do Run(3,n); od;
for n in [2..5] do Run(5,n); od;
for n in [2..4] do Run(7,n); od;
QUIT_GAP(0);
