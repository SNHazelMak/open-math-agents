# Necessary-condition census (no Maxes needed): primes p with |G|_p = p, |C_G(x)| = p for x of order p,
# and |N_G(P)| = p*q with q prime. Two configurations in one group need >= 2 such primes.
Census := function(name, out)
  local t, p, n, cls, i, nG, c, res;
  t := CharacterTable(name); res := [];
  for p in Set(Factors(Size(t))) do
    if Size(t) mod p^2 <> 0 then
      cls := Filtered([1..NrConjugacyClasses(t)], i -> OrdersClassRepresentatives(t)[i] = p);
      c := List(cls, i -> SizesCentralizers(t)[i]);
      if ForAll(c, x -> x = p) then
        nG := Size(t) * (p - 1) / Sum(cls, i -> SizesConjugacyClasses(t)[i]);
        if IsInt(nG / p) and IsPrimeInt(nG / p) then Add(res, [p, nG / p]); fi;
      fi;
    fi;
  od;
  AppendTo(out, name, " NEC ", res, "\n");
end;;
names := AllCharacterTableNames(IsSimple, true, IsDuplicateTable, false);;
out := Concatenation(OUTDIR, "/census_nec.txt");; PrintTo(out, "");
for nm in names do if not IsAbelian(CharacterTable(nm)) then Census(nm, out); fi; od;
AppendTo(out, "DONE ", Length(names), "\n");
