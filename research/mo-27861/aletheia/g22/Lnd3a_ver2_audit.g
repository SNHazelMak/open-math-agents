Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();

ensureV2 := function(b, msg)
  if not b then Error(msg); fi;
end;;
brV2 := function(x,y) return x*y/x/y; end;;

# Fix the kernel and each fibre above the chosen generators of the base.
relV2 := function(P,U,S)
  local A,s;
  A:=Stabilizer(AutomorphismGroup(P),Set(U),OnSets);
  for s in GeneratorsOfGroup(S) do
    A:=Stabilizer(A,Set(RightCoset(U,s)),OnSets);
  od;
  ensureV2(ForAll(GeneratorsOfGroup(A),a->ForAll(GeneratorsOfGroup(P),
    x->x^a/x in U)),"incorrect fibre action");
  return A;
end;;

# Mixed-prime dihedral quotient, not nilpotent. Test all R, including
# elementwise (not merely simultaneous) commutation with the twisted maps.
mixedV2 := function(m)
  local Q,D,V,x,y,X,Y,z,B,a,b,act,P,S,U,R,q,A,k,T,psi,L,H,F,J,good,u,
        moved,C,s,fg,kg,diff,w,cc;
  Q:=DihedralGroup(m); D:=DihedralGroup(8); V:=DirectProduct(D,CyclicGroup(2));
  x:=First(Q,t->Order(t)=2 and not t in Centre(Q));
  y:=First(Q,t->Order(t)=2 and Order(t*x)=m/2);
  X:=First(D,t->Order(t)=2 and not t in Centre(D));
  Y:=First(D,t->Order(t)=2 and Order(t*X)=4);
  X:=Image(Embedding(V,1),X); Y:=Image(Embedding(V,1),Y);
  z:=GeneratorsOfGroup(Image(Embedding(V,2)))[1]; B:=[X,Y,z];
  a:=GroupHomomorphismByImages(V,V,B,[X*z,Y,z]);
  b:=GroupHomomorphismByImages(V,V,B,[X,Y*z,z]);
  act:=GroupHomomorphismByImages(Q,Group(a,b),[x,y],[a,b]);
  P:=SemidirectProduct(Q,act,V); S:=Image(Embedding(P,1)); U:=Kernel(Projection(P));
  H:=DerivedSubgroup(S); L:=CommutatorSubgroup(S,H); C:=Centre(U);
  ensureV2(not IsNilpotentGroup(Q) and not IsTrivial(L) and L<>H and
    IsTrivial(CommutatorSubgroup(H,U)) and IsSubgroup(Centre(P),C),"bad H input");
  R:=relV2(P,U,S); kg:=GeneratorsOfGroup(U); fg:=GeneratorsOfGroup(S);
  A:=Concatenation(kg,fg); T:=[];
  for q in S do
    psi:=GroupHomomorphismByImages(P,P,A,Concatenation(kg,List(fg,t->q*t/q)));
    ensureV2(psi<>fail and IsBijective(psi),"bad twist");
    diff:=Set(List(fg,t->brV2(q,t)));
    Add(T,[psi,diff]);
  od;
  moved:=0;
  for u in R do
    ensureV2(ForAll(GeneratorsOfGroup(L),s->s^u=s),"gamma3 moved");
    if ForAny(GeneratorsOfGroup(H),s->s^u<>s) then moved:=moved+1; fi;
    for w in T do
      ensureV2((u*w[1]=w[1]*u)=ForAll(w[2],s->s^u=s),"individual criterion");
    od;
  od;
  F:=Subgroup(R,Filtered(Elements(R),u->ForAll(GeneratorsOfGroup(H),s->s^u=s)));
  J:=Subgroup(R,List(kg,k->InnerAutomorphism(P,k)));
  ensureV2(IsNormal(R,J) and IsSubgroup(F,J) and IsSubgroup(F,Centre(R)),"F or J");
  cc:=NaturalHomomorphismByNormalSubgroup(R,J);
  good:=IsSubgroup(Image(cc,F),Centralizer(Image(cc),Image(cc,F)));
  ensureV2(good and moved>0,"output condition or weak fixture");
  Print("DIH ",m," |L|=",Size(L)," |R|=",Size(R)," movers=",moved,
        " |F+|=",Size(F)," |J+|=",Size(J)," individual tests=",Size(S)*Size(R),"\n");
end;;

# Generalized dihedral group on a 3-dimensional space, with a transvection
# on one plane. Enumerate all relative movers and all admissible subgroups.
localV2 := function()
  local W,B,tau,M,K,Q,i,j,k,A,a,b,act,P,pi,S,U,R,C,F,H,good,movers,active,
        g,h,J,t,r,n,jj,sharp,hit,total,noninv,ts,weak;
  W:=ElementaryAbelianGroup(27); B:=GeneratorsOfGroup(W);
  Q:=DihedralGroup(6); K:=CyclicGroup(2); M:=DirectProduct(Q,K);
  i:=Image(Embedding(M,1),First(Q,q->Order(q)=2));
  j:=Image(Embedding(M,1),First(Q,q->Order(q)=3));
  k:=GeneratorsOfGroup(Image(Embedding(M,2)))[1];
  tau:=GroupHomomorphismByImages(W,W,B,List(B,Inverse));
  a:=GroupHomomorphismByImages(W,W,B,[B[1],B[2]^-1,B[3]]);
  b:=GroupHomomorphismByImages(W,W,B,[B[1],B[2]*B[1],B[3]]);
  act:=GroupHomomorphismByImages(M,Group(a,b,tau),[i,j,k],[a,b,tau]);
  P:=SemidirectProduct(M,act,W); pi:=Projection(P)*Projection(M,1);
  S:=Image(Embedding(P,1),Image(Embedding(M,1))); U:=Kernel(pi);
  R:=relV2(P,U,S); C:=Centre(U); F:=Centralizer(U,S); H:=DerivedSubgroup(S);
  ensureV2(IsSubgroup(Centre(P),C) and not IsTrivial(CommutatorSubgroup(H,U)),
    "action should not kill the derived group");
  good:=Filtered(NormalSubgroups(U),J->IsSubgroup(F,J) and ForAll(U,
    t->t in F or ForAny(F,j->not brV2(t,j) in J)));
  movers:=Filtered(Elements(R),g->ForAny(H,q->q^g<>q));
  r:=function(B,g) return Length(Set(Elements(B),x->RightCoset(C,x^g/x))); end;
  total:=0; sharp:=0; noninv:=0; hit:=0;
  for g in movers do
    ts:=[];
    for h in [g,g^-1] do
      Append(ts,Filtered(List(S,s->s^h/s),t->not t in F));
    od;
    ensureV2(Length(ts)>0,"missing displacement");
    n:=r(U,g);
    for J in good do
      jj:=r(J,g);
      ensureV2(jj=r(J,g^-1) and jj<n,"index or strictness");
      if ForAny(J,j->not j^g in J) then noninv:=noninv+1; fi;
      for t in ts do
        weak:=Length(Set(Elements(J),j->brV2(t,j)));
        ensureV2(weak<=jj,"left inequality");
        if weak=jj and jj>1 then sharp:=sharp+1; fi;
        if jj=n-1 then hit:=hit+1; fi;
        total:=total+1;
      od;
    od;
  od;
  Print("LOCAL |P|=",Size(P)," |R|=",Size(R)," |F|=",Size(F)," admissible=",
    List(good,Size)," movers=",Length(movers)," tests=",total," left sharp>1=",sharp,
    " right gap=1=",hit," moved J pairs=",noninv,"\n");
  ensureV2(total>0 and Length(good)>1 and noninv>0,"weak local control");
end;;

# In both exceptional cases every isomorphism on the rank-two quotient
# lifts through Aut(N): compute the whole image, not a choice of section.
oddV2 := function(idx)
  local Q,L,N,Z,A,p,ind;
  Q:=SmallGroup(81,idx); L:=CommutatorSubgroup(Q,DerivedSubgroup(Q));
  N:=SmallGroup(27,3); Z:=Centre(N); A:=AutomorphismGroup(N);
  p:=NaturalHomomorphismByNormalSubgroup(N,Z);
  ind:=ActionHomomorphism(A,List(RightCosets(N,Z),Set),OnSets);
  ensureV2(IdGroup(Q/L)=IdGroup(N) and DerivedSubgroup(N)=Z and
    Size(Image(ind))=Size(AutomorphismGroup(Image(p))),"lifting failed");
  Print("ODD ",idx," Q/gamma3=",IdGroup(Q/L)," induced |Aut|=",Size(Image(ind)),"\n");
end;;
oddV2(7);
oddV2(8);
localV2();
mixedV2(24);
mixedV2(40);
Print("INDEPENDENT PASS\n");
QUIT_GAP(0);
