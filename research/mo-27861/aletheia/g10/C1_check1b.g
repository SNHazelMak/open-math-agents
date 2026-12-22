# C1_check1b.g : continuation of C1_check1.g (which hit its 900 s limit inside (b)); parts (c), (d), then the remaining (b) cases.
#  Original header: verification of the lemmas behind claim C1 (twisted-cycle reduction).
#  (a) Hol(C_n), n odd squarefree with p_i not dividing p_j - 1, is complete with abelianisation U(n).
#  (b) Aut(Hol(C_n) x K) = Hol(C_n) x F_T(K), T = U(n) (BCM + Hol complete), checked by IsomorphismGroups.
#  (c) C1_lib.g TwFMap agrees with the pipeline's FAMap (evolve/tower.g) on samples.
#  (d) Dirichlet realisation: primes p_j with gcd(p_j - 1, E) = t_j, pairwise p_i !| p_j - 1, and the
#      resulting Hol(C_n) has abelianisation (tensor Z/E) equal to the requested T.
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g10/C1_lib.g");
OUTF := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g10/C1_check1b_out.txt";
PrintTo(OUTF, "");
Out := function(arg) AppendTo(OUTF, Concatenation(List(arg, String)), "\n"); end;

Hol := function(n)
  local U;
  U := Filtered([1 .. n - 1], u -> Gcd(u, n) = 1);
  return Group(Concatenation([PermList(List([0 .. n - 1], x -> (x + 1) mod n + 1))],
    List(U, u -> PermList(List([0 .. n - 1], x -> (u * x) mod n + 1)))));
end;

CondOK := function(n)
  local ps;
  ps := Set(Factors(n));
  return ForAll(ps, p -> ForAll(ps, q -> p = q or (q - 1) mod p <> 0));
end;

# (c)
FAMap := function(K, inv)
  local r, D, emb, gensD, AK, iso, P, hom, S, gens, i, Z, Om;
  r := Length(inv);
  D := CallFuncList(DirectProduct, List([1 .. r], i -> K));
  emb := List([1 .. r], i -> Embedding(D, i));
  gensD := Concatenation(List(emb, e -> List(GeneratorsOfGroup(K), x -> Image(e, x))));
  AK := AutomorphismGroup(K);
  iso := IsomorphismPermGroup(AK);
  P := Image(iso);
  hom := GroupHomomorphismByImages(P, AutomorphismGroup(D), GeneratorsOfGroup(P),
    List(GeneratorsOfGroup(P), function(p)
      local a;
      a := PreImagesRepresentative(iso, p);
      return GroupHomomorphismByImages(D, D, gensD,
        Concatenation(List(emb, e -> List(GeneratorsOfGroup(K), x -> Image(e, Image(a, x))))));
    end));
  S := SemidirectProduct(P, hom, D);
  gens := List(GeneratorsOfGroup(P), x -> Image(Embedding(S, 1), x));
  Z := Centre(K);
  for i in [1 .. r] do
    Om := Filtered(AsList(Z), z -> IsOne(z^inv[i]));
    Append(gens, List(Om, z -> Image(Embedding(S, 2), Image(emb[i], z))));
  od;
  if gens = [] then return TrivialGroup(IsPermGroup); fi;
  return Subgroup(S, gens);
end;
Out("(c) TwFMap vs FAMap");
nagree := 0; ntot := 0;
for id in [[4, 2], [8, 2], [8, 3], [8, 4], [12, 2], [12, 4], [16, 3], [16, 5], [18, 5], [24, 4], [24, 10], [27, 3]] do
  K := SmallGroup(id);
  dat := TwAutData(K);
  for inv in [[2], [3], [4], [2, 2], [2, 3], [4, 2], [9]] do
    F1 := TwFMap(dat, inv); F2 := FAMap(K, inv);
    if Size(F1) <= 2000 and IdGroupsAvailable(Size(F1)) then
      ntot := ntot + 1;
      ok := Size(F1) = Size(F2) and IdGroup(TwSmall(F1)) = IdGroup(TwSmall(F2));
      if ok then nagree := nagree + 1; else Out("DISAGREE K=", id, " inv=", inv); fi;
    fi;
  od;
od;
Out("agree ", nagree, " / ", ntot);

# (d)
Realise := function(E, ts, M)
  local ps, t, p;
  ps := [];
  p := Maximum(M, E);
  for t in ts do
    repeat p := NextPrimeInt(p);
    until Gcd(p - 1, E) = t and ForAll(ps, q -> (p - 1) mod q <> 0);
    Add(ps, p);
  od;
  return ps;
end;
Out("(d) Dirichlet realisation");
for c in [[12, [2, 12]], [12, [6, 6, 2]], [45, [3, 5, 15]], [8, [2, 4, 8]], [20, [10, 4]]] do
  Ebd := c[1]; ts := c[2];
  ps := Realise(Ebd, ts, 20);
  n := Product(ps);
  ab := AbelianInvariants(Units(ZmodnZ(n)));
  Out("Ebd=", Ebd, " T=", ts, " primes=", ps, " pairwise-ok=", CondOK(n),
      " U(n) tensor Z/Ebd =", SortedList(Filtered(List(ab, a -> Gcd(a, Ebd)), x -> x > 1)),
      " T=", SortedList(AbelianInvariants(AbelianGroup(ts))),
      " match=", SortedList(Filtered(List(ab, a -> Gcd(a, Ebd)), x -> x > 1)) = SortedList(AbelianInvariants(AbelianGroup(ts))));
od;
H := Hol(Product(Realise(4, [2, 4], 3)));
Out("complete check for n=", NrMovedPoints(H), ": |Aut|=|H| ", Size(AutomorphismGroup(H)) = Size(H), " Z=1 ", IsTrivial(Centre(H)));

# (b, continued) remaining cases of (b), most expensive last
Out("(b) Aut(Hol(C_n) x K) vs Hol(C_n) x F_T(K) -- remaining cases");
PPInv := function(G) return Collected(Flat(List(AbelianInvariants(G), x -> List(Collected(Factors(x)), c -> c[1]^c[2])))); end;
PPList := function(G) return Flat(List(PPInv(G), c -> ListWithIdenticalEntries(c[2], c[1]))); end;
for c in [[15, [16, 3]], [35, [4, 1]], [35, [6, 2]], [35, [8, 3]], [35, [4, 2]]] do
  n := c[1]; id := c[2];
  H := Hol(n);
  inv := PPList(H);
  K := SmallGroup(id);
  G := DirectProduct(H, K);
  A := TwSmall(AutomorphismGroup(G));
  F := TwFMap(TwAutData(K), inv);
  B := TwSmall(DirectProduct(H, TwSmall(F)));
  Out("n=", n, " T=", inv, " K=", id, " |Aut(HxK)|=", Size(A), " |H x F_T(K)|=", Size(B),
      " iso=", IsomorphismGroups(A, B) <> fail);
od;
Out("DONE");
QUIT;