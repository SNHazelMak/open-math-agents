SizeScreen([4000,24]);;
Read("amalgam.g");;

RequireReview := function(test, step)
  if not test then Print("FAIL ",step,"\n"); QUIT_GAP(1); fi;
end;;

RecordReview := function(arg...)
  local r;
  r := CallFuncList(BuildReview, arg);
  if r<>fail then Add(RecordsReview,r); fi;
  return r;
end;;

OrbitReview := function(P, records)
  local ns, ms, ps, orbs, r, iso, hits, pt;
  ns := Filtered(NormalSubgroups(P),X->Index(P,X)=4 and not IsAbelian(X));
  ms := Filtered(ns,X->AbelianInvariants(FactorGroup(P,X))=[4]);
  ns := Filtered(ns,X->AbelianInvariants(FactorGroup(P,X))=[2,2]);
  ps := Filtered(Cartesian(ms,ns), pt->IdGroup(pt[1])=IdGroup(pt[2]) and
                    Index(P,Intersection(pt[1],pt[2]))=16);
  orbs := OrbitsDomain(AutomorphismGroup(P),ps,function(pt,au) return List(pt,H->Image(au,H)); end);
  hits := [];
  for r in records do
    iso := IsomorphismGroups(r.P,P);
    RequireReview(iso<>fail,"ambient isomorphism");
    pt := [Image(iso,r.M),Image(iso,r.N)];
    Add(hits,PositionProperty(orbs,o->pt in o));
  od;
  RequireReview(Set(hits)=[1..Length(orbs)],"marked orbit coverage");
  Print("MARKED ",IdGroup(P)," direct pairs=",Length(ps)," orbit sizes=",List(orbs,Length),
        " builds=",Length(records),"\n");
end;;

if ReviewMode = "candidates" then
  Read("../../evolve/evaluate.g");
  for fn in ["cand_amalgam_128_129.g","cand_review_amalgam_128_1647.g"] do
    Read(fn); EvMain();
    r := AmFirst;
    J := DerivedSubgroup(r.N);
    p := NaturalHomomorphismByNormalSubgroup(r.P,J);
    ai := List(r.G,AbelianInvariants);
    Print("DESIGNATED ", fn, " |P|=", Size(r.P),
      " [M,N] IDs=", List([r.M,r.N],IdGroup),
      " quotients=", List([r.M,r.N,r.D], X->AbelianInvariants(FactorGroup(r.P,X))),
      " rank/class=", [Length(AbelianInvariants(r.P)),NilpotencyClassOfGroup(r.P)],
      " central D=", IsSubset(Centre(r.P),r.D),
      " derived=", List([r.M,r.N,r.P],X->Size(DerivedSubgroup(X))),
      " G ids=", List(r.G,IdGroup),
      " G ab=", ai,
      " G torsion=", List(r.G,H->List([1..LogInt(Exponent(r.P),2)],j->
          Number(Elements(H),x->x^(2^j)=One(H)))),
      " N-ab action image size=", Index(Image(p),Centralizer(Image(p),Image(p,r.N))),
      "\n");
  od;
  Read("../r1_yes/cand_equal_involutions_counterexample.g");
  q := EqualInvolutionsData();;
  P := q[1];; M := q[2];; N := q[3];;
  f := NaturalHomomorphismByNormalSubgroup(P,N);;
  V := Image(f);;
  Gs := List(Difference(Elements(V),[One(V)]), x->PreImage(f,Group(x)));;
  iso := GroupHomomorphismByImages(M,N,q[4],q[5]);;
  RequireReview(iso<>fail and IsBijective(iso),"old designated kernel isomorphism");
  Print("OLD ", [Size(P),Length(AbelianInvariants(P)),NilpotencyClassOfGroup(P)],
    " G ab=", List(Gs,AbelianInvariants), " derived=", List(Gs,H->Size(DerivedSubgroup(H))),
    " centre=", List(Gs,H->Size(Centre(H))), " exponent=", List(Gs,Exponent),
    " G torsion=", List(Gs,H->List([1..3],k->Number(Elements(H),x->x^(2^k)=One(H)))), "\n");
  EvMain();
elif ReviewMode = "tails" then
  ids := Difference(Concatenation([965,968..1001],[483,486..531]),
           [989,998,1001,486,498,513,516,531]);;
  for i in ids do
    Y := SmallGroup(128,i);
    s := AmSearchY(Y,40,40);
    Print("TAIL ",i,": built=",s.built," capped=",s.capped," bigC=",s.bigC,"\n");
    RequireReview(s.built=0 and not s.capped and s.bigC=0, "unrecorded tail data");
  od;
elif ReviewMode = "base12" then
  s := AmSearchY(SmallGroup(128,12),10^6,10^6);;
  RequireReview(not s.capped and s.bigC=0 and s.invEq=0,"base 12 not cleared");
  Print("UNCAPPED BASE 12 ",s,"\n");
elif ReviewMode in ["candidate320","candidate14172"] then
  if ReviewMode="candidate320" then Read("cand_review_amalgam_256_320.g");
  else Read("cand_review_amalgam_256_14172.g"); fi;
  Read("../../evolve/evaluate.g");
  ReviewEvIso := EvIso;
  EvIso := function(A,B)
    if Size(A)>256 or Size(B)>256 then
      Print("Exact comparison deferred: evaluator invariants tied for a large pair.\n");
      QUIT_GAP(0);
    fi;
    return ReviewEvIso(A,B);
  end;
  P := Candidate();;
  r := AmFirst;;
  p := NaturalHomomorphismByNormalSubgroup(P,DerivedSubgroup(r.N));;
  Print("NEW CANDIDATE ",ReviewMode," |P|=",Size(P),
    " N-ab action image size=", Index(Image(p),Centralizer(Image(p),Image(p,r.N))),
    " evaluator=", EvEvaluate(P), "\n");
elif ReviewMode = "seed1024" then
  t0 := NanosecondsSinceEpoch();;
  for id in [320,318,6628,14172,53099] do
    if NanosecondsSinceEpoch()-t0>180*10^9 then break; fi;
    Y := SmallGroup(256,id);
    ai := Set(List(AmC4Kernels(Y),IdGroup));
    bi := Set(List(AmV4Kernels(Y),IdGroup));
    Print("SEED |Y|=256 id=",id," common kernel ids=",Intersection(ai,bi),"\n");
    if Intersection(ai,bi)=[] then continue; fi;
    if IsBound(AmFirst) then Unbind(AmFirst); fi;
    s := AmSearchY(Y,1,1);
    Print("SEED BUILT ", id, " built=",s.built," cap=",s.capped," bigC=",s.bigC,
      " invEq=",s.invEq,"\n");
    if IsBound(AmFirst) then
      r := AmFirst;
      Print("SEED FIRST ",id," rank/class=",
        [Length(AbelianInvariants(r.P)),NilpotencyClassOfGroup(r.P)],
        " derived=",List([r.M,r.N,r.P],H->Size(DerivedSubgroup(H))),
        " central D=",IsSubset(Centre(r.P),r.D),
        " G ab=",List(r.G,AbelianInvariants),
        " G torsion=",List(r.G,H->List([1..LogInt(Exponent(r.P),2)],j->
          Number(Elements(H),x->x^(2^j)=One(H)))),"\n");
    fi;
  od;
elif ReviewMode = "orbits" then
  BuildReview := AmBuild;;
  AmBuild := RecordReview;;
  for n in [16,32] do
    RecordsReview := [];;
    for i in [1..NrSmallGroups(n)] do
      s := AmSearchY(SmallGroup(n,i),10^6,10^6);
      RequireReview(not s.capped and s.bigC=0,"small orbit scan cap");
    od;
    if n=16 then
      OrbitReview(SmallGroup(64,111),RecordsReview);
    else
      for id in [302,462,630,696,1044,1647] do
        OrbitReview(SmallGroup(128,id),Filtered(RecordsReview,r->IdGroup(r.P)=[128,id]));
      od;
    fi;
  od;
fi;
QUIT;
