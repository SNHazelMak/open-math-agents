Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
# Converse (part B) of Theorem Lop: if a class<=2 p-group P (p odd) has a nontrivial automorphism tau of order
# dividing p-1, the eigenspace construction of the proof yields graded data relative to B = Z(P)
# satisfying (i),(ii),(iii), and the automorphism sigma built from the data by part (A) equals tau.
Reset(GlobalMersenneTwister,8);

# idempotent projection pi_v on an abelian tau-invariant section, given the action f (a function)
Proj := function(f,z,v,p,N,t)
  local c,k,res,y;
  c:=(p-1)^-1 mod N; res:=One(z); y:=z;
  for k in [0..p-2] do
    res:=res*y^((c*PowerModInt(t,(-v*k) mod (p-1),N)) mod N);
    y:=f(y);
  od;
  return res;
end;

ConverseCheck := function(P,tau,p)
  local N,t,Z,nat,Q,fZ,fQ,Zv,Qw,xs,ws,es,v,w,q,x,z,s,u,zv,gens,imgs,sigma,i,j,ok,bs,vs,b;
  N:=Exponent(P); t:=PowerModInt(PrimitiveRootMod(N),N/p,N);
  Z:=Centre(P); nat:=NaturalHomomorphismByNormalSubgroup(P,Z); Q:=Image(nat);
  fZ:=z->Image(tau,z);
  fQ:=q->Image(nat,Image(tau,PreImagesRepresentative(nat,q)));
  Zv:=List([0..p-2],v->Subgroup(Z,List(GeneratorsOfGroup(Z),g->Proj(fZ,g,v,p,N,t))));
  if Product(List(Zv,Size))<>Size(Z) then return "ZDECOMP"; fi;
  for v in [0..p-2] do
    if ForAny(GeneratorsOfGroup(Zv[v+1]),g->fZ(g)<>g^PowerModInt(t,v,N)) then return "ZEIGEN"; fi;
  od;
  Qw:=List([0..p-2],w->Subgroup(Q,List(GeneratorsOfGroup(Q),g->Proj(fQ,g,w,p,N,t))));
  if Product(List(Qw,Size))<>Size(Q) then return "QDECOMP"; fi;
  xs:=[]; ws:=[]; es:=[];
  for w in [0..p-2] do
    s:=PowerModInt(t,w,N);
    for q in IndependentGeneratorsOfAbelianGroup(Qw[w+1]) do
      x:=PreImagesRepresentative(nat,q);
      z:=x^-s*Image(tau,x);
      if not z in Z then return "ZNOTCENTRAL"; fi;
      if not IsOne(Proj(fZ,z,w,p,N,t)) then return "PIWNONTRIV"; fi;
      u:=One(P);
      for v in Difference([0..p-2],[w]) do
        zv:=Proj(fZ,z,v,p,N,t);
        u:=u*zv^((s-PowerModInt(t,v,N))^-1 mod N);
      od;
      x:=x*u;
      if Image(tau,x)<>x^s then return "LIFT"; fi;
      Add(xs,x); Add(ws,w); Add(es,Order(q));
    od;
  od;
  # (i),(ii)
  for i in [1..Length(xs)] do
    if not xs[i]^es[i] in Zv[ws[i]+1] then return "HYP_i"; fi;
    for j in [i+1..Length(xs)] do
      if not Comm(xs[i],xs[j]) in Zv[((ws[i]+ws[j]) mod (p-1))+1] then return "HYP_ii"; fi;
    od;
  od;
  # (iii)
  if ForAll(ws,w->w=0) and ForAll([1..p-2],v->Size(Zv[v+1])=1) then return "HYP_iii"; fi;
  # part (A) construction
  bs:=[]; vs:=[];
  for v in [0..p-2] do for b in GeneratorsOfGroup(Zv[v+1]) do Add(bs,b); Add(vs,v); od; od;
  gens:=Concatenation(xs,bs);
  imgs:=Concatenation(List([1..Length(xs)],i->xs[i]^PowerModInt(t,ws[i],N)),
                      List([1..Length(bs)],k->bs[k]^PowerModInt(t,vs[k],N)));
  sigma:=GroupHomomorphismByImages(P,P,gens,imgs);
  if sigma=fail or not IsBijective(sigma) then return "SIGMA"; fi;
  if ForAny(GeneratorsOfGroup(P),g->Image(sigma,g)<>Image(tau,g)) then return "SIGMANEQTAU"; fi;
  return "OK";
end;

FindTau := function(A,p)
  local q,S,g,o;
  for q in Intersection(PrimeDivisors(p-1),PrimeDivisors(Size(A))) do
    S:=SylowSubgroup(A,q);
    g:=First(GeneratorsOfGroup(S),h->Order(h)>1);
    o:=Order(g); g:=g^(o/q);
    if Order(g)<>q then Error("q"); fi;
    return g;
  od;
  return fail;
end;

Run8 := function(p,n,range)
  local i,P,A,tau,res,ngrp,nt,nok,nbad,nnone;
  ngrp:=0; nt:=0; nok:=0; nbad:=0; nnone:=0;
  for i in range do
    P:=SmallGroup(p^n,i);
    if NilpotencyClassOfGroup(P)>2 then continue; fi;
    ngrp:=ngrp+1;
    A:=AutomorphismGroup(P);
    tau:=FindTau(A,p);
    if tau=fail then nnone:=nnone+1; Print("NO automorphism of order dividing p-1: ",[p^n,i]," |Aut|=",Collected(Factors(Size(A))),"\n"); continue; fi;
    nt:=nt+1;
    res:=ConverseCheck(P,tau,p);
    if res="OK" then nok:=nok+1; else nbad:=nbad+1; Print("CONVERSE FAIL ",[p^n,i]," ",res,"\n"); fi;
  od;
  Print("RUN8 ",p^n," ",range[1],"..",range[Length(range)]," class<=2 ",ngrp," with tau ",nt," converse OK ",nok," FAIL ",nbad," none ",nnone,"\n");
end;
