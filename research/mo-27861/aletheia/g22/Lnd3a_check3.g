# Lnd3a check 3 (= check 2 plus twisted-section tests on the mover g): positive mover controls over class >= 3 bases (D16, SD16, Q16, D32).
# N = D8^4 with the Lnp2 shear action through Q^ab = C2^2 (so alpha(Q')=1 and
# alpha fixes Z(N): hypothesis (H)).  g cycles kernel factors and multiplies the
# two section generators by diagonal kernel elements.  We check that g is an
# automorphism over Q moving s(Q'), condition (1) for J=1 and for every normal
# J<=F satisfying (1) (if few), and the class-free inequality (2) for every
# active t (both signs, all x in Q).
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
Cm := function(a,b) return a*b*a^-1*b^-1; end;

Control := function(Q)
  local D8, xy0, xy, N, A, ng, zi, nn, acts, i, j, c, images, aut, act, P, iso, S, emb,
        U, X, Y, F, C, diagonal, base, img, g, h, eps, x, t, active, rN, rJ, ts, ok, k, D, cyc, pairs, psis, G3;
  D8 := SmallGroup(8,3);
  xy0 := First(Tuples(Filtered(AsList(D8),x->Order(x)=2),2),p->Size(Group(p))=8);
  N := DirectProduct(D8,D8,D8,D8);
  A := [[0,1,0,1],[1,1,1,0],[0,1,0,1],[1,0,1,1]];
  ng := List([1..4],i->List(xy0,x->Image(Embedding(N,i),x)));
  zi := List(ng,p->Comm(p[1],p[2]));
  nn := Concatenation(ng);
  acts := [];
  for i in [1,2] do
    images := ShallowCopy(nn);
    for j in [1..4] do
      c := Product([1..4],k->zi[k]^A[k][j]);
      images[2*j+1-i] := images[2*j+1-i]*c;
    od;
    aut := GroupHomomorphismByImages(N,N,nn,images);
    Add(acts,aut);
  od;
  # try all generating pairs of Q (up to a bound) until the candidate g is a homomorphism
  pairs := Filtered(Tuples(AsList(Q),2), p -> Size(Group(p)) = Size(Q));
  for xy in pairs do
    act := GroupHomomorphismByImages(Q,Group(acts),xy,acts);
    if act = fail then continue; fi;
    P := SemidirectProduct(Q,act,N); iso := IsomorphismPcGroup(P);
    S := Embedding(P,1)*iso; emb := Embedding(P,2)*iso; P := Image(iso);
    U := Image(emb); X := List(xy,x->Image(S,x)); Y := Image(S);
    diagonal := List([1,2],k->Product(ng,p->Image(emb,p[k])));
    base := Concatenation(X,List(nn,x->Image(emb,x)));
    img := Concatenation(List([1,2],k->X[k]*diagonal[k]),
                         List(Concatenation(ng{[2,3,4,1]}),x->Image(emb,x)));
    g := GroupHomomorphismByImages(P,P,base,img);
    if g = fail or not IsBijective(g) then continue; fi;
    # found
    F := Centralizer(U,Y);
    C := Intersection(U, Centre(P));
    D := DerivedSubgroup(Q);
    ok := rec(Q := IdGroup(Q), classQ := NilpotencyClassOfGroup(Q), orderP := Size(P),
              H_ZNcentral := IsSubgroup(Centre(P), Centre(U)) and C = Centre(U),
              alphaKillsQder := ForAll(GeneratorsOfGroup(D), z -> IsSubgroup(Centralizer(P, Image(S,z)), U)),
              overQ := ForAll(base,v->Image(g,v)*v^-1 in U),
              movesDer := not ForAll(GeneratorsOfGroup(D), z -> Image(g,Image(S,z)) = Image(S,z)),
              sizeF := Size(F), cond1J1 := IsSubgroup(F, Centralizer(U,F)));
    rN := Size(Set(AsList(U), b -> RightCoset(C, Image(g,b)*b^-1)));
    rJ := 1;
    active := 0; ts := [];
    for eps in [1,-1] do
      h := g^eps;
      for x in AsList(Q) do
        t := Image(h, Image(S,x)) * Image(S,x)^-1;
        if not t in F then active := active + 1; AddSet(ts, 1); fi;
      od;
    od;
    ok.rN := rN; ok.rJ1 := rJ; ok.activeT := active;
    ok.ineq2_J1 := (active > 0) and ForAll(ts, v -> v <= rJ) and rJ < rN;
    psis := List(xy, q -> GroupHomomorphismByImages(P, P, base,
              Concatenation(List(xy, y -> Image(S, y^q)), List(nn, v -> Image(emb, v)))));
    ok.psiAut := ForAll(psis, f -> f <> fail and IsBijective(f));
    G3 := CommutatorSubgroup(D, Q);
    ok.gFixesGamma3 := ForAll(GeneratorsOfGroup(G3), z -> Image(g, Image(S,z)) = Image(S,z));
    ok.crit3perGen := ForAll([1,2], k -> (g*psis[k] = psis[k]*g) =
          ForAll(AsList(Q), y -> Image(g, Image(S, Comm(xy[k],y))) = Image(S, Comm(xy[k],y))));
    ok.gCommutesAllPsi := ForAll(psis, f -> g*f = f*g);
    ok.innerCommutePsi := ForAll(GeneratorsOfGroup(U), v -> ForAll(psis,
          f -> ConjugatorAutomorphism(P,v)*f = f*ConjugatorAutomorphism(P,v)));
    Print(ok, "\n");
    return;
  od;
  Print("Q=", IdGroup(Q), " no generating pair makes the candidate g a homomorphism\n");
end;

for Q in [SmallGroup(16,7), SmallGroup(16,8), SmallGroup(16,9), SmallGroup(32,18), SmallGroup(32,19), SmallGroup(32,20)] do
  Control(Q);
od;
Print("CHECK3 DONE\n");
QUIT_GAP(0);

