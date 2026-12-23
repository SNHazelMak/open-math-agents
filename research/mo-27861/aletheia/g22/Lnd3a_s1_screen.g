Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

L3Check := function(ok,msg)
  if not ok then ScreenFail(msg); fi;
end;;

L3Comm := function(a,b) return a*b/a/b; end;;
L3Central := function(U,V)
  return ForAll(GeneratorsOfGroup(U),u->
    ForAll(GeneratorsOfGroup(V),v->u*v=v*u));
end;;
L3H := function(S,N)
  return L3Central(DerivedSubgroup(S),N) and L3Central(S,Center(N));
end;;

# Stabilize the kernel and the individual fibres of a generating set.
L3Relative := function(pi)
  local P,Q,N,A,R,x;
  P:=Source(pi); Q:=Range(pi); N:=Kernel(pi); A:=AutomorphismGroup(P);
  R:=Stabilizer(A,AsSet(N),OnSets);
  for x in GeneratorsOfGroup(Q) do
    R:=Stabilizer(R,AsSet(RightCoset(N,PreImagesRepresentative(pi,x))),OnSets);
  od;
  return R;
end;;

# Build actual pairs in a permutation direct product. One lift per
# generator together with the whole kernel generates the fibre product.
L3Next := function(pi)
  local P,Q,N,A,R,i,j,D,pair,T,p,lifts;
  P:=Source(pi); Q:=Range(pi); N:=Kernel(pi);
  A:=AutomorphismGroup(P); R:=L3Relative(pi);
  i:=IsomorphismPermGroup(Q); j:=IsomorphismPermGroup(A);
  D:=DirectProduct(Image(i),Image(j));
  pair:=function(q,f)
    # GAP multiplies mappings in right-action order, opposite to composition.
    return Image(Embedding(D,1),Image(i,q))*Image(Embedding(D,2),Image(j,f)^-1);
  end;
  lifts:=List(GeneratorsOfGroup(Q),q->
    pair(q,InnerAutomorphism(P,PreImagesRepresentative(pi,q)^-1)));
  T:=Subgroup(D,Concatenation(lifts,List(GeneratorsOfGroup(R),r->pair(One(Q),r))));
  p:=RestrictedMapping(Projection(D,1),T)*InverseGeneralMapping(i);
  L3Check(Size(T)=Size(Q)*Size(R) and IsSurjective(p),"bad pair group");
  return rec(R:=R,T:=T,p:=p,pair:=pair,aut:=j);
end;;

L3A := function(pi,s)
  local P,Q,N,step,D,G3,qs,psi,q,rule,f,sec,gs,ps,pairs,u,v,fix,moved;
  P:=Source(pi); Q:=Range(pi); N:=Kernel(pi);
  L3Check(ForAll(GeneratorsOfGroup(Q),x->Image(pi,Image(s,x))=x)
    and L3H(Image(s),N),"A: invalid H input");
  step:=L3Next(pi);
  D:=DerivedSubgroup(Q); G3:=CommutatorSubgroup(D,Q);
  qs:=Elements(Q); psi:=[]; gs:=GeneratorsOfGroup(P);
  for q in qs do
    rule:=function(y)
      local x;
      x:=Image(pi,y);
      return y/Image(s,x)*Image(s,q*x/q);
    end;
    f:=GroupHomomorphismByImages(P,P,gs,List(gs,rule));
    L3Check(f<>fail and IsBijective(f) and
      ForAll(Elements(P),y->Image(f,y)=rule(y)),"A: psi is not an automorphism");
    Add(psi,f);
  od;
  pairs:=List([1..Length(qs)],k->step.pair(qs[k],psi[k]));
  L3Check(ForAll(pairs,y->y in step.T),"A: psi pair outside successor");
  sec:=GroupHomomorphismByImages(Q,step.T,qs,pairs);
  L3Check(sec<>fail and ForAll(qs,x->Image(step.p,Image(sec,x))=x),
    "A: psi pairs do not give a section");
  ps:=List(psi,f->Image(step.aut,f)); moved:=0;
  for u in Elements(step.R) do
    L3Check(ForAll(Elements(G3),x->Image(u,Image(s,x))=Image(s,x)),
      "A: gamma3 moved");
    fix:=ForAll(Elements(D),x->Image(u,Image(s,x))=Image(s,x));
    if not fix then moved:=moved+1; fi;
    v:=Image(step.aut,u);
    L3Check(fix=ForAll(ps,w->v*w=w*v),"A: commutation equivalence");
  od;
  L3Check(L3H(Image(sec),Kernel(step.p)),"A: successor H fails");
  Print("A: |P|=",Size(P)," |gamma3|=",Size(G3)," moved=",moved,
    "/",Size(step.R),"\n");
  return moved;
end;;

L3Examples := function()
  local Q,N,P,r,z,a,b,h,s,U,t,act,cs;
  Q:=DihedralGroup(16); N:=SmallGroup(32,27);
  r:=First(Elements(Q),x->Order(x)=8);
  z:=First(Elements(Q),x->Order(x)=2 and x*r<>r*x);
  a:=First(Elements(N),x->Order(x)=4 and
    ForAny(GeneratorsOfGroup(AutomorphismGroup(N)),v->Image(v,x^2)<>x^2)
    and ForAny(Elements(N),y->Order(y)=2 and x^y=x^-1));
  b:=First(Elements(N),y->Order(y)=2 and a^y=a^-1);
  h:=GroupHomomorphismByImages(Q,N,[r,z],[a,b]);
  P:=DirectProduct(Q,N);
  s:=GroupHomomorphismByImages(Q,P,[r,z],List([r,z],x->
    Image(Embedding(P,1),x)*Image(Embedding(P,2),Image(h,x))));
  L3Check(L3A(Projection(P,1),s)>0,"missing noncommuting relative automorphisms");

  # An outer involution makes these split covers genuinely nondirect.
  for N in [SmallGroup(8,3),SmallGroup(8,4)] do
    U:=AutomorphismGroup(N);
    t:=First(Elements(U),x->Order(x)=2 and not IsInnerAutomorphism(x));
    act:=GroupHomomorphismByImages(Q,U,[r,z],[One(U),t]);
    P:=SemidirectProduct(Q,act,N);
    cs:=ComplementClassesRepresentatives(P,Kernel(Projection(P)));
    L3Check(not ForAny(cs,S->L3Central(S,Kernel(Projection(P)))),
      "missing nondirect example");
    L3A(Projection(P),Embedding(P,1));
  od;
end;;

L3B := function(pi,s,autos)
  local P,Q,N,C,F,modC,Js,J,g,ts,x,u,t,rN,rJ,k,sharp,strict,moves,r;
  P:=Source(pi); Q:=Range(pi); N:=Kernel(pi); C:=Center(N);
  F:=Centralizer(N,Image(s)); modC:=NaturalHomomorphismByNormalSubgroup(N,C);
  L3Check(IsSubgroup(Center(P),C) and
    ForAll(Elements(Q),x->Image(pi,Image(s,x))=x),"B: invalid section or center");
  Js:=Filtered(NormalSubgroups(N),J->IsSubgroup(F,J) and
    ForAll(Elements(N),t->t in F or ForAny(Elements(F),x->not L3Comm(t,x) in J)));
  SortBy(Js,J->-Size(J));
  L3Check(Length(Js)>0,"B: no admissible J");
  sharp:=0; strict:=0; moves:=0;
  for g in autos do
    L3Check(IsBijective(g) and ForAll(GeneratorsOfGroup(P),x->
      Image(pi,Image(g,x))=Image(pi,x)),"B: invalid relative automorphism");
    if ForAll(Elements(DerivedSubgroup(Q)),x->Image(g,Image(s,x))=Image(s,x)) then
      continue;
    fi;
    moves:=moves+1;
    ts:=[];
    for u in [g,InverseGeneralMapping(g)] do
      for x in Elements(Image(s)) do
        t:=Image(u,x)/x;
        if not t in F then AddSet(ts,t); fi;
      od;
    od;
    L3Check(Length(ts)>0,"B: no displacement outside F");
    r:=B->Length(Set(Elements(B),x->Image(modC,Image(g,x)/x)));
    rN:=r(N);
    for J in Js do
      rJ:=r(J);
      L3Check(rJ<rN,"B: r_J not strictly smaller than r_N");
      if rJ+1=rN then strict:=strict+1; fi;
      for t in ts do
        k:=Length(Set(Elements(J),x->L3Comm(t,x)));
        if k=rJ and k>1 then sharp:=sharp+1; fi;
        L3Check(k<=rJ,Concatenation("B: commutator bound |[t,J]|=",String(k),
          " r_J=",String(rJ)," r_N=",String(rN)));
      od;
    od;
  od;
  Print("B: |P|=",Size(P)," |C|=",Size(C)," |F|=",Size(F)," J sizes=",
    List(Js,Size)," movers=",moves," sharp=",sharp," unit gap=",strict,"\n");
  L3Check(moves>0 and strict>0,"B: missing movers or unit gap");
  return sharp;
end;;

# S3 acts on a two-dimensional module over F3 and, in the larger case,
# also on its sign twist. Swapping the blocks twists a reflection by
# the kernel involution. Conjugation by a vector moves the derived image.
L3Modules := function(large)
  local V,b,Q,x,y,W,w,t,m,a,d,c,act,P,pi,s,B,T,X,Y,g,autos;
  Q:=SmallGroup(6,1); x:=First(Elements(Q),q->Order(q)=2);
  y:=First(Elements(Q),q->Order(q)=3);
  if large then
    V:=ElementaryAbelianGroup(81); W:=DirectProduct(CyclicGroup(2),Q);
  else
    V:=ElementaryAbelianGroup(9); W:=DirectProduct(CyclicGroup(2),Q,CyclicGroup(2));
  fi;
  w:=Embedding(W,2); t:=GeneratorsOfGroup(W)[1]; b:=GeneratorsOfGroup(V);
  m:=ls->GroupHomomorphismByImages(V,V,b,ls);
  a:=m(List(b,Inverse));
  if large then
    d:=m([b[1],b[2]^-1,b[3]^-1,b[4]]);
    c:=m([b[1],b[2]*b[1],b[3],b[4]*b[3]]);
    act:=GroupHomomorphismByImages(W,Group([a,d,c]),
      [t,Image(w,x),Image(w,y)],[a,d,c]);
  else
    d:=m([b[1],b[2]^-1]); c:=m([b[1],b[2]*b[1]]);
    act:=GroupHomomorphismByImages(W,Group([a,d,c]),
      [t,Image(w,x),Image(w,y),GeneratorsOfGroup(W)[4]],[a,d,c,IdentityMapping(V)]);
  fi;
  P:=SemidirectProduct(W,act,V);
  pi:=Projection(P)*Projection(W,2); s:=w*Embedding(P,1);
  if large then
    B:=List(b,v->Image(Embedding(P,2),v));
    T:=Image(Embedding(P,1),t); X:=Image(s,x); Y:=Image(s,y);
    g:=GroupHomomorphismByImages(P,P,Concatenation([T,X,Y],B),
      [T,T*X,Y,B[3],B[4],B[1],B[2]]);
    autos:=List(Elements(Kernel(pi)),n->InnerAutomorphism(P,n));
    autos:=Concatenation(List(autos,u->g*u),autos);
    L3Check(L3B(pi,s,autos)>0,"B: no nontrivial equality case");
  else
    L3B(pi,s,Elements(L3Relative(pi)));
  fi;
end;;

L3Global := function()
  local Q,N,P,pi,step,iso,pc,i,cs,K,z;
  # Verify periodicity over Q, not just equality of group orders.
  for Q in [SmallGroup(6,1),DihedralGroup(16)] do
    N:=SmallGroup(6,1); P:=DirectProduct(Q,N); pi:=Projection(P,1);
    step:=L3Next(pi);
    iso:=GroupHomomorphismByImages(P,step.T,GeneratorsOfGroup(P),
      List(GeneratorsOfGroup(P),x->step.pair(Image(pi,x),InnerAutomorphism(P,x^-1))));
    L3Check(iso<>fail and IsBijective(iso) and ForAll(Elements(P),x->
      Image(step.p,Image(iso,x))=Image(pi,x)),"C: failed periodic control");
    cs:=ComplementClassesRepresentatives(P,Kernel(pi));
    L3Check(ForAny(cs,S->L3H(S,Kernel(pi))) and
      ForAny(cs,S->L3Central(S,Kernel(pi))),"C: periodic directness");
    Print("C: verified period one over ",IdGroup(Q),"\n");
  od;
  # Nonsplit central extensions of the dihedral group of order eight.
  for P in [DihedralGroup(16),QuaternionGroup(16)] do
    pi:=NaturalHomomorphismByNormalSubgroup(P,Center(P));
    L3Check(IdGroup(Range(pi))=[8,3] and
      IsEmpty(ComplementClassesRepresentatives(P,Kernel(pi))),"C: expected nonsplit");
    for i in [1..3] do
      step:=L3Next(pi); pc:=IsomorphismPcGroup(step.T);
      pi:=InverseGeneralMapping(pc)*step.p;
      K:=Kernel(pi); cs:=ComplementClassesRepresentatives(Source(pi),K);
      z:=Number(cs,S->L3H(S,K));
      Print("C: ",IdGroup(P)," level ",i," size ",Size(Source(pi))," H classes ",z,"\n");
      if i=3 then L3Check(z>0,"C: no H at third successor"); fi;
    od;
  od;
end;;

L3Modules(true);
L3Modules(false);
L3Examples();
L3Global();
ScreenPass();
