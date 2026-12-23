Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

LndMinGain := 4;;

# Fixing the generating cosets individually fixes every coset, including
# the identity coset. No characteristic-kernel assumption is needed.
LndCosets := function(K,H)
  return List(SmallGeneratingSet(H),h->AsSet(RightCoset(K,h)));
end;;

LndRelativeOrder := function(Q,act,N)
  local S,iso,P,K,H,A,els,sets,perms;
  S:=SemidirectProduct(Q,act,N);
  iso:=IsomorphismPcGroup(S);
  P:=Image(iso);
  K:=Image(iso,Image(Embedding(S,2)));
  H:=Image(iso,Image(Embedding(S,1)));
  if Size(P)<>Size(Q)*Size(N) or Size(K)<>Size(N) or
     Size(Intersection(K,H))<>1 or not IsNormal(P,K) then
    ScreenFail("invalid split cover");
  fi;
  A:=AutomorphismGroup(P);
  els:=AsSSortedList(P);
  sets:=List(LndCosets(K,H),s->Set(s,x->PositionSorted(els,x)));
  perms:=Group(List(GeneratorsOfGroup(A),f->Permutation(f,els)));
  return Size(A)/Length(Orbit(perms,sets,OnTuplesSets));
end;;

LndSeed := function()
  local P,K,H,A,R,conj,act,r;
  P:=SmallGroup(128,1401);
  K:=First(NormalSubgroups(P),k->Size(k)=16 and IdGroup(k)=[16,3]
           and IdGroup(P/k)=[8,3]);
  if K=fail then ScreenFail("no seed kernel"); fi;
  H:=Representative(ComplementClassesRepresentatives(P,K));
  # A complement element acts by an inner automorphism on K precisely
  # when it belongs to K*C_P(K).
  if IdGroup(H)<>[8,3] or Centralizer(H,K)<>Center(H) or
     Centralizer(H,Center(K))<>H or
     Intersection(H,ClosureGroup(K,Centralizer(P,K)))<>Center(H) then
    ScreenFail("seed is not a centre-fixing outer V4 action");
  fi;
  A:=AutomorphismGroup(P);
  R:=Stabilizer(A,LndCosets(K,H),OnTuplesSets);
  Print("seed |K|=",Size(K)," |R|=",Size(R),"\n");
  if Size(R)<>256 then ScreenFail("wrong seed relative order"); fi;
  if Size(R)<Size(K)*2^LndMinGain then ScreenFail("seed below gain bound"); fi;
  # The splitting H lifts to inner automorphisms of P, acting on R.
  conj:=function(h)
    local a;
    a:=InnerAutomorphism(P,h);
    return GroupHomomorphismByFunction(R,R,r->r^a,r->r^(a^-1));
  end;
  act:=GroupHomomorphismByFunction(H,AutomorphismGroup(R),conj);
  if Size(H)*Size(R)<>2048 then ScreenFail("wrong successor order"); fi;
  r:=LndRelativeOrder(H,act,R);
  Print("successor |R|=",r,"\n");
  if r<>350490707179057918771200 or
     r<>2^44*3^5*5^2*7^2*17*31*127 or IsPrimePowerInt(r) then
    ScreenFail("wrong successor relative order or factorization");
  fi;
end;;

# Select central shears fixing Z(N) whose image meets Inn(N) trivially.
LndActions := function(N)
  local A,C,I,X,pairs,groups;
  A:=AutomorphismGroup(N);
  C:=Stabilizer(A,GeneratorsOfGroup(Center(N)),OnTuples);
  I:=InnerAutomorphismsAutomorphismGroup(A);
  X:=Filtered(Elements(C),f->Order(f)=2 and not f in I and
        ForAll(GeneratorsOfGroup(N),n->n^-1*n^f in Center(N)));
  pairs:=Filtered(Combinations(X,2),p->p[1]*p[2]=p[2]*p[1]
                            and not p[1]*p[2] in I);
  groups:=Set(pairs,p->Group(p));
  return List(Orbits(C,groups),o->o[1]);
end;;

# Bases in one Aut(Q) orbit give isomorphic covers after changing the
# quotient coordinates, which conjugates the relative stabilizers.
LndBase := function(Q)
  local pr,V,B,bases;
  pr:=NaturalHomomorphismByNormalSubgroup(Q,Center(Q));
  V:=Image(pr);
  if IdGroup(V)<>[4,2] then ScreenFail("unexpected central quotient"); fi;
  B:=Group(List(GeneratorsOfGroup(AutomorphismGroup(Q)),
                f->InducedAutomorphism(pr,f)));
  bases:=Filtered(Cartesian(AsList(V),AsList(V)),b->Size(Group(b))=4);
  return rec(Q:=Q,pr:=pr,orbits:=Orbits(B,bases,OnTuples));
end;;

LndSmall := function()
  local bases,N,actions,v,b,o,act,r,nclasses,count8,count16,minratio;
  bases:=List(Filtered(AllSmallGroups(Size,[8,16]),
                      q->NilpotencyClassOfGroup(q)=2),LndBase);
  nclasses:=0; count8:=0; count16:=0; minratio:=infinity;
  for N in AllSmallGroups(Size,[1,2,4,8,16]) do
    if not IsAbelian(N) then
      actions:=LndActions(N);
      nclasses:=nclasses+Length(actions);
      for b in bases do
        if Size(b.Q)=8 or IdGroup(N)=[16,3] then
          for v in actions do
            for o in b.orbits do
              act:=b.pr*GroupHomomorphismByImages(Image(b.pr),v,
                                                  o[1],SmallGeneratingSet(v));
              r:=LndRelativeOrder(b.Q,act,N);
              if r<Size(N)*2^LndMinGain then
                ScreenFail(Concatenation("low gain for [N,Q,|R|]=",
                  String([IdGroup(N),IdGroup(b.Q),r])));
              fi;
              minratio:=Minimum(minratio,r/Size(N));
              if Size(b.Q)=8 then count8:=count8+Length(o);
              else count16:=count16+Length(o); fi;
            od;
          od;
        fi;
      od;
      Print(IdGroup(N)," classes=",Length(actions)," cumulative covers=",
            [count8,count16],"\n");
    fi;
  od;
  # For order 16 test the six central-quotient identifications per pair,
  # not any further choices of quotient map in the reported extension.
  if nclasses<>42 or count8<>504 or count16<>576 or minratio<>2^LndMinGain then
    ScreenFail("action census or minimum gain mismatch");
  fi;
end;;

LndOdd := function()
  local Q,N,z,pr,gens,forms,ng,shears,proj,act,r;
  Q:=SmallGroup(27,3);
  N:=DirectProduct(SmallGroup(27,3),CyclicGroup(3));
  z:=GeneratorsOfGroup(Image(Embedding(N,2)))[1];
  pr:=NaturalHomomorphismByNormalSubgroup(N,Center(N));
  gens:=SmallGeneratingSet(Image(pr));
  forms:=List([[z,One(N)],[One(N),z]],
              s->GroupHomomorphismByImages(Image(pr),N,gens,s));
  ng:=GeneratorsOfGroup(N);
  shears:=List(forms,f->GroupHomomorphismByImages(N,N,ng,
                   List(ng,x->x*Image(f,Image(pr,x)))));
  proj:=NaturalHomomorphismByNormalSubgroup(Q,Center(Q));
  act:=proj*GroupHomomorphismByImages(Image(proj),Group(shears),
                                    SmallGeneratingSet(Image(proj)),shears);
  if Size(Image(act))<>9 or z in DerivedSubgroup(N) then
    ScreenFail("degenerate odd-prime shear");
  fi;
  r:=LndRelativeOrder(Q,act,N);
  Print("odd shear |K|=",Size(N)," |R|=",r,"\n");
  if r<Size(N)*3^4 then ScreenFail("low gain for odd central shear"); fi;
end;;

LndSeed();
LndOdd();
LndSmall();
ScreenPass();
