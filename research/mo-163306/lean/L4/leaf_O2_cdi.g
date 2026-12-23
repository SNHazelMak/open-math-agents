# L4 leaf_O2: mechanical screen of Lemma CD-I (CD interval lemma).
# For every normal X of P with m(X) = m(P):
#   (a) CD(X) = { A in CD(P) : A <= X and C_P(A) <= X };
#   (b) CD(X) = CD(P) meet [K_X, H_X];
#   (c) if H_P <= X then CD(X) = CD(P);
#   (d) conversely, if some A in CD(P) has A C_P(A) <= X then m(X) = m(P).
SizeScreen([4000,24]);
LoadPackage("smallgrp");
tested := 0; eqm := 0; bad := 0;
Check := function(P)
  local subs, cents, sz, wP, mP, CDP, X, inX, wX, mX, CDX, pred, HX, KX, HP, i, ok, hasPair;
  subs := Flat(List(ConjugacyClassesSubgroups(P), Elements));
  cents := List(subs, A -> Centralizer(P, A));
  sz := List(subs, Size);
  wP := List([1..Length(subs)], i -> sz[i]*Size(cents[i]));
  mP := Maximum(wP);
  CDP := Filtered([1..Length(subs)], i -> wP[i] = mP);
  HP := First(CDP, i -> ForAll(CDP, j -> IsSubset(subs[i], subs[j])));
  for X in NormalSubgroups(P) do
    tested := tested + 1;
    inX := Filtered([1..Length(subs)], i -> IsSubset(X, subs[i]));
    wX := List(inX, i -> sz[i]*Size(Intersection(cents[i], X)));
    mX := Maximum(wX);
    hasPair := ForAny(CDP, i -> IsSubset(X, subs[i]) and IsSubset(X, cents[i]));
    if hasPair <> (mX = mP) then bad := bad + 1; Print("BAD(d) ", IdGroup(P), "\n"); fi;
    if mX = mP then
      eqm := eqm + 1;
      CDX := Set(Filtered([1..Length(inX)], k -> wX[k] = mX), k -> inX[k]);
      pred := Set(Filtered(CDP, i -> IsSubset(X, subs[i]) and IsSubset(X, cents[i])));
      if CDX <> pred then bad := bad + 1; Print("BAD(a) ", IdGroup(P), "\n"); fi;
      HX := First(CDX, i -> ForAll(CDX, j -> IsSubset(subs[i], subs[j])));
      KX := First(CDX, i -> ForAll(CDX, j -> IsSubset(subs[j], subs[i])));
      pred := Set(Filtered(CDP, i -> IsSubset(subs[HX], subs[i]) and IsSubset(subs[i], subs[KX])));
      if CDX <> pred then bad := bad + 1; Print("BAD(b) ", IdGroup(P), "\n"); fi;
      if IsSubset(X, subs[HP]) and CDX <> Set(CDP) then bad := bad + 1; Print("BAD(c) ", IdGroup(P), "\n"); fi;
    fi;
  od;
end;
for n in [8, 16, 32, 64] do
  for k in [1..NrSmallGroups(n)] do Check(SmallGroup(n, k)); od;
  Print("order ", n, " done: normal X tested ", tested, ", with m(X)=m(P) ", eqm, ", bad ", bad, "\n");
od;
QUIT;
