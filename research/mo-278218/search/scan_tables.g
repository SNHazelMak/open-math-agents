# Scan ATLAS simple groups (CTblLib tables with known Maxes) for primes p with the mo-278218 configuration:
# |G|_p = p, |N_G(P)| = p*q with q prime, and N_G(P) the unique maximal subgroup containing P.
# For a maximal K with p | |K|, the number of conjugates of K containing P equals |N_G(P)| / |N_K(P_K)|.
NOrd := function(t, p)  # order of the normaliser of a Sylow p-subgroup of order p, from a character table
  local n, i;
  n := 0;
  for i in [1..NrConjugacyClasses(t)] do
    if OrdersClassRepresentatives(t)[i] = p then n := n + SizesConjugacyClasses(t)[i]; fi;
  od;
  if n = 0 then return fail; fi;
  return Size(t) * (p - 1) / n;
end;;
ScanTable := function(name, out)
  local t, mx, p, nG, q, tot, K, tk, good, res;
  t := CharacterTable(name);
  if not HasMaxes(t) then AppendTo(out, name, " NOMAXES\n"); return; fi;
  mx := List(Maxes(t), CharacterTable);
  good := [];
  for p in Set(Factors(Size(t))) do
    if p > 2 and Size(t) mod p^2 <> 0 then
      nG := NOrd(t, p); q := nG / p;
      if IsInt(q) and IsPrimeInt(q) then
        tot := 0;
        for tk in mx do
          if Size(tk) mod p = 0 then tot := tot + nG / NOrd(tk, p); fi;
        od;
        res := [p, q, tot, List(Filtered(mx, x -> Size(x) mod p = 0), Identifier)];
        AppendTo(out, name, " cand ", res, "\n");
        if tot = 1 and ForAny(mx, x -> Size(x) = nG) then Add(good, [p, q]); fi;
      fi;
    fi;
  od;
  AppendTo(out, name, " GOOD ", good, "\n");
end;;
names := AllCharacterTableNames(IsSimple, true, IsDuplicateTable, false);;
out := Concatenation(OUTDIR, "/scan_tables.txt");;
PrintTo(out, "");
for nm in names do
  if not IsAbelian(CharacterTable(nm)) then ScanTable(nm, out); fi;
od;
AppendTo(out, "DONE ", Length(names), "\n");

