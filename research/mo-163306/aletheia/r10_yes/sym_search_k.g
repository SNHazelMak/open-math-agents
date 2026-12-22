# r10 YES draft_2: K-MOVED variant of sym_search.g (phi(a) = PHIA, default 1, so K = M Phi(P) is moved by sigma).
# Also reports whether sigma(D) = D (DFIX) or not (DMOVED).
# P = 2-quotient of <a,b,u | sigma-closed relators>, sigma: a->b->(ab)^-1, u->u (order 3).
# N = ker(P->C2^2 : a,b), M = ker(phi : a->2, b->0, u->1 in C4). sigma fixes N, moves M.
# Then G1,G2,G3 are permuted by sigma, so only M ~ N is in question.
# Usage: set SEED, CLS, TRIALS before reading. Optional globals (draft_2 versioning):
#   WUI    : indices of allowed twists w in WUL. If UNBOUND the historical v1 schedule is used
#            (w = 1, no twist draw, Random([2..5]) pool draws, tag without twist index) -- this is how
#            t0, s1, s2 were produced. If bound: v2 schedule (Random([2..6]) draws, one twist draw per trial).
#   OUTTAG : if bound, best candidate is written to cand_<OUTTAG>.g; if unbound nothing is written.
#   ORBCLOSE : if true, the reduction subgroup is the full sigma-orbit closure of g (default false = historical).
# Every tested final P is re-checked: sigma must induce an automorphism of P (checked map); else "FINALSIGMA-FAIL".
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/evolve/evaluate.g");;
F := FreeGroup("a","b","u");; fa:=F.1;; fb:=F.2;; fu:=F.3;;
R10WU := fa^0;; R10Sg := w -> MappedWord(w, [fa,fb,fu], [fb, (fa*fb)^-1, fu*R10WU]);;
R10Orb := w -> [w, R10Sg(w), R10Sg(R10Sg(w))];;
R10Comm2 := function(x,y) return x^-1*y^-1*x*y; end;;
R10Pool := [fa^4, fa^8, fu^8, fu^16, R10Comm2(fa,fu)^2, R10Comm2(fa,fu)^4, (fa*fu)^8, R10Comm2(fa,fb)^2,
  R10Comm2(fa,fb)^4, (fa*fb^-1)^4, R10Comm2(fa^2,fu), R10Comm2(fa,fu^2), fa^2*fu^4, fu^4*R10Comm2(fa,fb),
  R10Comm2(R10Comm2(fa,fb),fu), R10Comm2(R10Comm2(fa,fu),fu), R10Comm2(R10Comm2(fa,fu),fa), fa^4*R10Comm2(fa,fu)^2,
  fu^4*fa^2*fb^2, R10Comm2(fa,fu)*R10Comm2(fb,fu)^-1*fa^2, fa^2*fb^-2*R10Comm2(fa,fb), (fa*fu)^4*fu^4,
  R10Comm2(fa^2,fb), R10Comm2(fa,fb)^2*fu^8, fa^-2*R10Comm2(fu,fa)^2, R10Comm2(fu^2,fa)*fb^4];;
C4 := CyclicGroup(IsPcGroup,4);; c4 := MinimalGeneratingSet(C4)[1];;
R10HIST := not IsBound(WUI);;
if R10HIST then WUI := [1];; fi;
if not IsBound(ORBCLOSE) then ORBCLOSE := false;; fi;
if not IsBound(PHIA) then PHIA := 1;; fi;
R10dm := [0,0];;
WUL := [fa^0, fa^2, fa^-1*fb^-1*fa*fb, fa^4, fa^2*fb^2, fa^-1*fu^-1*fa*fu]{WUI};;
R10vc := [0,0,0,0,0,0,0];; # [ab, centre, lcs, other, finalsigma-ok, finalsigma-fail, admissible-4096-region]
V4 := ElementaryAbelianGroup(IsPcGroup,4);; v4 := MinimalGeneratingSet(V4);;
R10Cheap := G -> [Size(G), AbelianInvariants(G), Size(Centre(G)), Size(DerivedSubgroup(G)),
  AbelianInvariants(DerivedSubgroup(G)), NilpotencyClassOfGroup(G), Exponent(G)];;
R10best := [];; R10bestscore := -1;; t0 := Runtime();; R10ntested := 0;;
R10SymReduce := function(Q, qa, qb, qu, T, wu)
  # random sigma-invariant central quotient inside T (T = sigma-invariant, in kerphi of all 3 maps)
  local Z, g, L, sQ, cand;
  sQ := GroupHomomorphismByImagesNC(Q, Q, [qa,qb,qu], [qb,(qa*qb)^-1,qu*MappedWord(wu,[fa,fb,fu],[qa,qb,qu])]);
  Z := Intersection(Centre(Q), T);
  Z := Omega(Z, 2, 1);
  if Size(Z) = 1 then return fail; fi;
  g := Random(Z); if g = One(Q) then g := First(Elements(Z), x -> x <> One(Q)); fi;
  if ORBCLOSE then
    L := Subgroup(Q, [g]);
    while ForAny(GeneratorsOfGroup(L), x -> not Image(sQ, x) in L) do
      L := ClosureGroup(L, List(GeneratorsOfGroup(L), x -> Image(sQ, x)));
    od;
  else
    L := Subgroup(Q, [g, Image(sQ,g), Image(sQ,Image(sQ,g))]);
  fi;
  return L;
end;;
R10TestP := function(P, pa, pb, pu, tag)
  local phi, nu, M, N, im, in_, sc, ss, Nd;
  phi := GroupHomomorphismByImages(P, C4, [pa,pb,pu], [c4^PHIA, One(C4), c4]);
  nu := GroupHomomorphismByImages(P, V4, [pa,pb,pu], [v4[1], v4[2], One(V4)]);
  if phi = fail or nu = fail then return -1; fi;
  if Size(Image(phi)) <> 4 then return -1; fi;
  M := Kernel(phi); N := Kernel(nu);
  R10ntested := R10ntested + 1;
  ss := GroupHomomorphismByImages(P, P, [pa,pb,pu], [pb,(pa*pb)^-1,pu*MappedWord(R10WU,[fa,fb,fu],[pa,pb,pu])]);
  if ss = fail or not IsBijective(ss) then R10vc[6] := R10vc[6]+1; Print("FINALSIGMA-FAIL ", tag, "\n");
  else R10vc[5] := R10vc[5]+1;
    if Image(ss, Intersection(M,N)) = Intersection(M,N) then R10dm[1] := R10dm[1]+1; else R10dm[2] := R10dm[2]+1; fi; fi;
  im := R10Cheap(M); in_ := R10Cheap(N);
  if im[2] <> in_[2] then R10vc[1] := R10vc[1]+1;
  elif im[3] <> in_[3] then R10vc[2] := R10vc[2]+1;
  elif List(LowerCentralSeries(M),Size) <> List(LowerCentralSeries(N),Size) then R10vc[3] := R10vc[3]+1;
    Print("SEP-LCS ", tag, " ", List(LowerCentralSeries(M),Size), " ", List(LowerCentralSeries(N),Size), "\n");
  else R10vc[4] := R10vc[4]+1; fi;
  if Size(P) = 4096 and in_[4] = 16 and Product(in_[2]) = 64 then R10vc[7] := R10vc[7]+1;
    Print("REGION4096 ", tag, " Nab=", in_[2], " Mab=", im[2], "\n"); fi;
  sc := EvMatch(im, in_);
  if sc = 1 then
    im := EvInv(M); in_ := EvInv(N); sc := 1 + EvMatch(im, in_);
    Print("FULLCHEAP ", tag, " |P|=", Size(P), " inv=", sc, "\n");
    if sc = 2 then
      if IsomorphismGroups(M, N) <> fail then Print("WITNESS!!! ", tag, "\n"); sc := 3; fi;
    fi;
  fi;
  if sc > R10bestscore then R10bestscore := sc; R10best := [tag, Size(P), im, in_]; if IsBound(OUTTAG) then
    PrintTo(Concatenation("cand_", OUTTAG, ".g"), "# tag ", tag, " cheap-match ", sc, "\n# M: ", im{[1..7]}, "\n# N: ", in_{[1..7]}, "\nCandidate:=function() return PcGroupCode(", CodePcGroup(P), ",", Size(P), "); end;;\n"); fi;
    Print("R10best ", sc, " ", tag, " |P|=", Size(P), " M:", im{[1..7]}, " N:", in_{[1..7]}, "\n"); fi;
  return sc;
end;;
R10RunTrial := function(rels, cls)
  local G, ep, Q, qa, qb, qu, T, L, k, sQ, P, hom, phi, tag, i;
  G := F / Concatenation(List(rels, R10Orb));
  ep := EpimorphismPGroup(G, 2, cls);
  Q := Image(ep);
  qa := Image(ep, G.1); qb := Image(ep, G.2); qu := Image(ep, G.3);
  if R10HIST then tag := [List(rels, r -> Position(R10Pool, r)), cls]; else tag := [List(rels, r -> Position(R10Pool, r)), cls, Position(WUL, R10WU)]; fi;
  Print("Q ", tag, " ", Size(Q), "\n");
  if Size(Q) < 4096 then return; fi;
  if Size(Q) > 2^20 then return; fi;
  phi := GroupHomomorphismByImages(Q, C4, [qa,qb,qu], [c4^PHIA, One(C4), c4]);
  if phi = fail then return; fi;
  sQ := GroupHomomorphismByImages(Q, Q, [qa,qb,qu], [qb,(qa*qb)^-1,qu*MappedWord(R10WU,[fa,fb,fu],[qa,qb,qu])]);
  if sQ = fail or not IsBijective(sQ) then Print("nosigma\n"); return; fi;
  T := Intersection(Kernel(phi), Image(sQ, Kernel(phi)), Image(sQ, Image(sQ, Kernel(phi))));
  for k in [1..3] do
    P := Q; T := T; hom := IdentityMapping(Q);
    while Size(P) > 8192 or (Size(P) >= 4096 and Random([1..3]) = 1 and k > 1) do
      L := R10SymReduce(Image(hom), Image(hom,qa), Image(hom,qb), Image(hom,qu), Image(hom,T), R10WU);
      if L = fail then break; fi;
      hom := hom * NaturalHomomorphismByNormalSubgroup(Image(hom), L);
      P := Image(hom);
    od;
    if Size(P) >= 4096 and Size(P) <= 8192 then
      R10TestP(P, Image(hom,qa), Image(hom,qb), Image(hom,qu), Concatenation(tag,[k]));
    fi;
    if Size(Q) <= 8192 then break; fi;
  od;
end;;
Reset(GlobalMersenneTwister, SEED);; Reset(GlobalRandomSource, SEED);;
for trial in [1..TRIALS] do
  if Runtime() - t0 > 450000 then break; fi;
  if R10HIST then rels := Set(List([1..Random([2..5])], i -> Random(R10Pool))); else rels := Set(List([1..Random([2..6])], i -> Random(R10Pool))); fi;
  Add(rels, fa^8); Add(rels, fu^16);
  rels := Set(rels); if not R10HIST then R10WU := Random(WUL); fi;
  CALL_WITH_CATCH(R10RunTrial, [rels, Random(CLS)]);
od;
Print("COUNTS [ab,centre,lcs,other,finalsigma-ok,finalsigma-fail,region4096] ", R10vc, "\n");
Print("DFIX/DMOVED ", R10dm, "\n");
Print("DONE tested=", R10ntested, " R10best=", R10bestscore, " ", R10best, "\n");






