# O4_check2.g -- verification of Lemma S (splitting) and Lemma Z on small groups.
# Part 1 (Lemma S): every group G of order 2..LIMS with Z(G) <> 1 and |Aut G| <= 10^7:
#   (a) pi(Z(Aut G)) is contained in pi(Z G) union { primes of s-1 : s in pi(Z G) };
#   (b) for every prime r in pi(Z(Aut G)) \ pi(Z G) and an element alpha of order r
#       in Z(Aut G): with C = C_Z(alpha), E = [Z, alpha], N = { g : g^-1 g^alpha in C }:
#       N normal, G = N x E, Z(N) = C, gcd(|E|, |Z(N)|) = 1, Hom(N, E) = 1,
#       alpha fixed-point-free on E, and |Aut G| = |Aut N| |Aut E|.
# Part 2 (Lemma Z): every abelian s-group A of order <= LIMZ with |Aut A| <= 10^8:
#   every prime r <> s dividing |Z(Aut A)| divides s - 1.
LIMS := 127;; LIMZ := 2187;;
OUT := "O4_check2.out";;
PrintTo(OUT, "");
HomOrd := function(a, b)
  local x, y, r;
  r := 1;
  for x in a do for y in b do r := r * Gcd(x, y); od; od;
  return r;
end;
nS := 0;; nSkip := 0;; nSplit := 0;; bad := [];;
for n in [2 .. LIMS] do
  for i in [1 .. NrSmallGroups(n)] do
    G := SmallGroup(n, i);
    ZG := Centre(G);
    if IsTrivial(ZG) then continue; fi;
    A := AutomorphismGroup(G);
    if Size(A) > 10^7 then nSkip := nSkip + 1; continue; fi;
    nS := nS + 1;
    ZA := Centre(A);
    piZ := Set(Factors(Size(ZG)));
    allowed := Union(piZ, Union(List(piZ, s -> Filtered(Set(Factors(s - 1)), x -> x > 1))));
    outside := Difference(Filtered(Set(Factors(Size(ZA))), x -> x > 1), piZ);
    if not IsSubset(allowed, outside) then Add(bad, [n, i, "a", outside]); fi;
    for r in outside do
      nSplit := nSplit + 1;
      alpha := First(Elements(ZA), x -> Order(x) = r);
      cz := Subgroup(G, Filtered(Elements(ZG), z -> Image(alpha, z) = z));
      ez := Subgroup(G, List(Elements(ZG), z -> z^-1 * Image(alpha, z)));
      nn := Subgroup(G, Filtered(Elements(G), g -> g^-1 * Image(alpha, g) in cz));
      ok := IsNormal(G, nn) and IsTrivial(Intersection(nn, ez)) and Size(nn) * Size(ez) = n
            and Centre(nn) = cz and Gcd(Size(ez), Size(cz)) = 1
            and HomOrd(AbelianInvariants(nn), AbelianInvariants(ez)) = 1
            and ForAll(Elements(ez), e -> e = One(G) or Image(alpha, e) <> e)
            and Size(A) = Size(AutomorphismGroup(nn)) * Size(AutomorphismGroup(ez));
      if not ok then Add(bad, [n, i, "b", r]); fi;
    od;
  od;
od;
AppendTo(OUT, "Lemma S: groups with Z<>1 checked ", nS, " skipped(|Aut|>10^7) ", nSkip,
         " outside-prime splittings verified ", nSplit, " failures ", bad, "\n");
nZ := 0;; badZ := [];;
for s in Filtered([2 .. LIMZ], IsPrime) do
  for e in [1 .. LogInt(LIMZ, s)] do
    for inv in Partitions(e) do
      Ab := AbelianGroup(List(inv, k -> s^k));
      A := AutomorphismGroup(Ab);
      if Size(A) > 10^8 then continue; fi;
      nZ := nZ + 1;
      rs := Difference(Set(Factors(Size(Centre(A)))), [1, s]);
      if not ForAll(rs, r -> (s - 1) mod r = 0) then Add(badZ, [s, inv, rs]); fi;
    od;
  od;
od;
AppendTo(OUT, "Lemma Z: abelian prime-power groups checked ", nZ, " failures ", badZ, "\n");
# Sharpness of the prime set: Z(G) = C2 x C2 and 3 | |Aut Z(G)|, yet 3 never divides |Z(Aut G)|
# (by Lemma S); example G = C2 x C2 x S3 (Z = C2^2) has |Z(Aut G)| printed below.
G := DirectProduct(CyclicGroup(2), CyclicGroup(2), SymmetricGroup(3));
AppendTo(OUT, "C2xC2xS3: |Z| = ", Size(Centre(G)), " |Z(Aut G)| = ", Size(Centre(AutomorphismGroup(G))), "\n");
AppendTo(OUT, "DONE\n");
QUIT;
