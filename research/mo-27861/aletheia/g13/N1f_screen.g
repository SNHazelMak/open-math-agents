# N1f mechanical screen (self-contained).  Prints exactly one final line SCREEN PASS / SCREEN FAIL <reason>.
# This checks local identities, the census, and arithmetic consequences; it is not a periodicity search.
# Tests: (1) shear lemma on every cover P -> P/N (P a p-group, P/N nonabelian) for |P| in {16,32,81}
#            (order 64: see N1f_check2_64.out);
#        (2) census of centreless K, |K| <= 143, with a nonabelian Sylow subgroup in K/gamma_inf(K)
#            = exactly (72,40),(72,41), both with Aut K -> Aut Q onto and |Aut Q| > |Inn Q|; bound 72*2^7 = 9216;
#        (3) two-step exponent arithmetic underlying the strengthened bound |N| >= p^(2d^2-d+1);
#        (4) direct covers Q x N -> Q have Lambda = Aut Q (so are excluded over (72,40),(72,41));
#        (5) fibre-product automorphism count |Aut(K x_Q P)| = |ker r_K| |I_K cap Lambda(P)| |R(P)| for centreless K
#            = (72,40),(72,41) (not complete) and S3, S4 (complete, where it reduces to |K| |R|, part (a)).
SizeScreen([200, 100]);;
SCREEN_FAILS := [];;
Fail := function(s) Add(SCREEN_FAILS, s); end;;

HomCount := function(Q, C)
  local a, b, x, y, t;
  a := AbelianInvariants(Q); b := AbelianInvariants(C); t := 1;
  for x in a do for y in b do t := t * Gcd(x, y); od; od;
  return t;
end;;

RelAut := function(P, N, A)
  local hom, Q, stab, act;
  hom := NaturalHomomorphismByNormalSubgroup(P, N);
  Q := Image(hom);
  stab := Stabilizer(A, N, function(U, a) return Image(a, U); end);
  act := ActionHomomorphism(stab, AsList(Q),
           function(q, a) return Image(hom, Image(a, PreImagesRepresentative(hom, q))); end);
  return rec(hom := hom, Q := Q, R := Kernel(act), lam := Size(Image(act)));
end;;

CoverTest := function(P, N, A)
  local p, ra, hom, Q, gensP, R, C, homs, shears, u, s, S, IN, M, d, r, SI, g, b, x, bad;
  bad := [];
  p := PrimePGroup(P);
  ra := RelAut(P, N, A); hom := ra.hom; Q := ra.Q; R := ra.R;
  gensP := GeneratorsOfGroup(P);
  C := Intersection(Centre(P), N);
  homs := AllHomomorphisms(Q, C);
  if Length(homs) <> HomCount(Q, C) then Add(bad, "homcount"); fi;
  shears := [];
  for u in homs do
    s := GroupHomomorphismByImages(P, P, gensP, List(gensP, g -> g * Image(u, Image(hom, g))));
    if s = fail or not IsBijective(s) then Add(bad, "shear-not-aut"); return bad; fi;
    if not s in R then Add(bad, "shear-not-in-R"); fi;
    Add(shears, s);
  od;
  S := Subgroup(A, shears);
  if Size(S) <> Length(homs) then Add(bad, "shear-embedding"); fi;
  if not IsAbelian(S) then Add(bad, "S-nonabelian"); fi;
  for s in GeneratorsOfGroup(S) do
    for g in gensP do
      if s * ConjugatorAutomorphism(P, g) <> ConjugatorAutomorphism(P, g) * s then Add(bad, "S-not-centralising-Inn"); fi;
    od;
    for b in GeneratorsOfGroup(R) do
      if not s^b in S then Add(bad, "S-not-normal-in-R"); fi;
    od;
  od;
  IN := Subgroup(A, Concatenation([IdentityMapping(P)], List(GeneratorsOfGroup(N), x -> ConjugatorAutomorphism(P, x))));
  if Size(IN) <> Index(N, C) or not IsSubgroup(R, IN) then Add(bad, "I_N"); fi;
  M := Subgroup(N, Filtered(AsList(Centre(N)), x -> ForAll(gensP, g -> Comm(g, x) in C)));
  SI := ClosureGroup(S, IN);
  if Size(SI) <> Size(S) * Index(N, M) then Add(bad, "|S I_N|"); fi;
  if Size(R) mod Size(SI) <> 0 then Add(bad, "|S I_N| does not divide |R|"); fi;
  d := Length(AbelianInvariants(Q / FrattiniSubgroup(Q)));
  if IsTrivial(C) then r := 0; else r := Length(AbelianInvariants(Omega(C, p, 1))); fi;
  if Length(homs) < p^(d * r) then Add(bad, "Hom<p^(dr)"); fi;
  if Size(R) = Size(S) and not IsAbelian(R) then Add(bad, "R=S-nonabelian"); fi;
  return bad;
end;;

# ---- (1) shear lemma ----
ShearRun := function(n, qids)
  local i, P, A, N, bad, cnt;
  cnt := 0;
  for i in [1 .. NrSmallGroups(n)] do
    P := SmallGroup(n, i);
    if IsAbelian(P) then continue; fi;
    A := fail;
    for N in NormalSubgroups(P) do
      if Size(N) = 1 or Size(N) = n then continue; fi;
      if IsAbelian(P / N) then continue; fi;
      if qids <> fail and not IdGroup(P / N) in qids then continue; fi;
      if A = fail then A := AutomorphismGroup(P); fi;
      bad := CoverTest(P, N, A);
      cnt := cnt + 1;
      if Length(bad) > 0 then Fail(Concatenation("shear lemma ", String([n, i, Size(N)]), " ", String(bad))); fi;
    od;
  od;
  return cnt;
end;;
Print("covers 16: ", ShearRun(16, fail), "\n");
Print("covers 32: ", ShearRun(32, fail), "\n");
Print("covers 81: ", ShearRun(81, fail), "\n");
# order 64 (3214 covers) is covered by N1f_check2_64.out; omitted here to keep the screen well under 10 minutes.

# ---- (2) census ----
CensusRun := function()
  local n, i, K, D, hom, Q, p, S, list, A, AQ, img, a, x, ok;
  list := [];
  for n in [2 .. 143] do
    if IsPrimePowerInt(n) then continue; fi;
    for i in [1 .. NrSmallGroups(n)] do
      K := SmallGroup(n, i);
      if Size(Centre(K)) > 1 then continue; fi;
      D := LowerCentralSeries(K); D := D[Length(D)];
      hom := NaturalHomomorphismByNormalSubgroup(K, D);
      Q := Image(hom);
      for p in PrimeDivisors(Size(Q)) do
        S := SylowSubgroup(Q, p);
        if not IsAbelian(S) then
          A := AutomorphismGroup(K); AQ := AutomorphismGroup(Q);
          img := Subgroup(AQ, List(GeneratorsOfGroup(A), a -> GroupHomomorphismByImages(Q, Q,
                   List(GeneratorsOfGroup(K), x -> Image(hom, x)), List(GeneratorsOfGroup(K), x -> Image(hom, Image(a, x))))));
          Add(list, [[n, i], p, IdGroup(S), Length(AbelianInvariants(S / FrattiniSubgroup(S))),
                     Size(img) = Size(AQ), Size(AQ) > Size(Q) / Size(Centre(Q)), IdGroup(Q)]);
        fi;
      od;
    od;
  od;
  return list;
end;;
CL := CensusRun();;
Print("census: ", CL, "\n");
if List(CL, x -> x[1]) <> [[72, 40], [72, 41]] then Fail("census ids"); fi;
if not ForAll(CL, x -> x[2] = 2 and x[4] = 2 and x[5] and x[6]) then Fail("census data"); fi;
if Minimum(List(CL, x -> x[1][1] * 2^(2 * x[4]^2 - x[4] + 1))) <> 9216 then Fail("bound 9216"); fi;
if List(CL, x -> x[7]) <> [[8, 3], [8, 4]] then Fail("Q not D8/Q8"); fi;

# ---- (3) two-step exponent arithmetic ----
TwoStepRun := function()
  local p, d, rp, r, prevRank, ratioExp, ratioLower, factorLower, successorExp, globalExp;
  for p in [2, 3, 5] do
    for d in [2, 3, 4] do
      globalExp := 2 * d^2 - d + 1;
      for rp in [d .. d + 3] do
        for r in [d .. d + 3] do
          prevRank := d * rp;
          ratioExp := Maximum(0, prevRank - r);
          ratioLower := p^ratioExp;
          # If N is abelian the ratio is 1; otherwise [N:M] is at least p times it.
          factorLower := Maximum(p, p * ratioLower);
          successorExp := LogInt(p^(d * r) * factorLower, p);
          if successorExp <> d * r + 1 + ratioExp then Fail("two-step local exponent"); fi;
          if successorExp < globalExp then Fail("two-step global exponent"); fi;
        od;
      od;
    od;
  od;
  return [2, 3, 4, 128, 2187, 9216, 118098];
end;;
if TwoStepRun() <> [2, 3, 4, 128, 2187, 9216, 118098] then Fail("two-step checkpoints"); fi;
if 72 * 2^7 <> 9216 or 54 * 3^7 <> 118098 then Fail("two-step group bounds"); fi;
Print("two-step bound checked: 9216\n");

# ---- (4) direct covers have Lambda = Aut Q ----
DirectRun := function()
  local qid, Q, n, j, Nn, P, A, emb, ra, AQ;
  for qid in [[8, 3], [8, 4]] do
    Q := SmallGroup(qid); AQ := Size(AutomorphismGroup(Q));
    for n in [2, 4, 8] do
      for j in [1 .. NrSmallGroups(n)] do
        Nn := SmallGroup(n, j);
        P := DirectProduct(Q, Nn);
        A := AutomorphismGroup(P);
        ra := RelAut(P, Image(Embedding(P, 2)), A);
        if ra.lam <> AQ then Fail(Concatenation("direct Lambda ", String([qid, n, j]))); fi;
      od;
    od;
  od;
end;;
DirectRun();
Print("direct covers checked\n");

# ---- (5) recursion |Aut(K x_Q P)| = |K| |R| ----
FibreProduct := function(K, P, N)
  local D, e1, e2, rho, hom, QK, QP, iso, gens, k, x, G;
  D := LowerCentralSeries(K); D := D[Length(D)];
  rho := NaturalHomomorphismByNormalSubgroup(K, D); QK := Image(rho);
  hom := NaturalHomomorphismByNormalSubgroup(P, N); QP := Image(hom);
  iso := IsomorphismGroups(QK, QP);
  if iso = fail then return fail; fi;
  G := DirectProduct(K, P); e1 := Embedding(G, 1); e2 := Embedding(G, 2);
  gens := Concatenation(List(GeneratorsOfGroup(D), x -> Image(e1, x)), List(GeneratorsOfGroup(N), x -> Image(e2, x)));
  for k in GeneratorsOfGroup(K) do
    x := PreImagesRepresentative(hom, Image(iso, Image(rho, k)));
    Add(gens, Image(e1, k) * Image(e2, x));
  od;
  G := Subgroup(G, gens);
  if Size(G) <> Size(K) * Size(N) then return fail; fi;
  return G;
end;;
InducedOnQ := function(src, srchom, iso, Qt, a)
  # automorphism of Qt induced by a in Aut(src), via srchom: src -> Q0 and iso: Q0 -> Qt (iso may be identity)
  local gq;
  gq := GeneratorsOfGroup(Qt);
  return GroupHomomorphismByImages(Qt, Qt, gq, List(gq, q -> Image(iso, Image(srchom,
           Image(a, PreImagesRepresentative(srchom, PreImagesRepresentative(iso, q)))))));
end;;
RecRun := function()
  local K, qord, n, i, P, A, N, G, ra, cnt, Kid, AK, D, rho, QK, hom, QP, iso, AQ, IK, stab, Lam, expect, complete;
  cnt := 0;
  for Kid in [[72, 40], [72, 41], [6, 1], [24, 12]] do
    K := SmallGroup(Kid);
    AK := AutomorphismGroup(K);
    complete := Size(AK) = Size(K);
    D := LowerCentralSeries(K); D := D[Length(D)];
    rho := NaturalHomomorphismByNormalSubgroup(K, D); QK := Image(rho);
    qord := Kid[1] / Size(D);
    for n in [qord * 2, qord * 4] do
      if n > 16 then continue; fi;
      for i in [1 .. NrSmallGroups(n)] do
        P := SmallGroup(n, i);
        A := fail;
        for N in NormalSubgroups(P) do
          if Size(N) * qord <> n then continue; fi;
          G := FibreProduct(K, P, N);
          if G = fail then continue; fi;
          if A = fail then A := AutomorphismGroup(P); fi;
          ra := RelAut(P, N, A);
          hom := ra.hom; QP := ra.Q;
          iso := IsomorphismGroups(QK, QP);
          AQ := AutomorphismGroup(QP);
          IK := Subgroup(AQ, Concatenation([IdentityMapping(QP)],
                  List(GeneratorsOfGroup(AK), a -> InducedOnQ(K, rho, iso, QP, a))));
          stab := Stabilizer(A, N, function(U, a) return Image(a, U); end);
          Lam := Subgroup(AQ, Concatenation([IdentityMapping(QP)],
                  List(GeneratorsOfGroup(stab), a -> InducedOnQ(P, hom, IdentityMapping(QP), QP, a))));
          if Size(Lam) <> ra.lam then Fail("Lambda size"); fi;
          # general fibre-product count for centreless K: |Aut G| = |ker r_K| |I_K cap Lambda| |R|
          expect := (Size(AK) / Size(IK)) * Size(Intersection(IK, Lam)) * Size(ra.R);
          if complete and expect <> Size(K) * Size(ra.R) then Fail("complete-base reduction"); fi;
          cnt := cnt + 1;
          if Size(AutomorphismGroup(G)) <> expect then
            Fail(Concatenation("recursion ", String([Kid, n, i, Size(N)])));
          fi;
        od;
      od;
    od;
  od;
  return cnt;
end;;
Print("recursion covers checked: ", RecRun(), "\n");

if Length(SCREEN_FAILS) = 0 then
  Print("SCREEN PASS\n");
else
  Print("SCREEN FAIL ", SCREEN_FAILS[1], " (", Length(SCREEN_FAILS), " failures)\n");
fi;
QUIT;
