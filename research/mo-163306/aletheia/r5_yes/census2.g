# Round 5 YES, draft 2: pair-level census with reproducible (count-based) caps.
# Reuses R5KernelsC4 / R5Inv from census.g.  For every compared pair prints one PAIR line with
# label, moved (tau(M) <> M), tauD (tau(D) = D), Dab (D abelian), first separator, and the M / N values there.
# Also records, for every fixed pair with abelian D, whether c_j(M) <> c_j(N) at the least level j with
# an element of order dividing 2^j in the coset D a^2 (Theorem 2 prediction: always true).
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r5_yes/census.g");;
SizeScreen([4000,24]);;

C2 := rec(pairs := 0, sep := List([1..10], i -> 0), cls := rec(), thm2 := [0, 0]);;

C2Bump := function(key)
  if not IsBound(C2.cls.(key)) then C2.cls.(key) := 0; fi;
  C2.cls.(key) := C2.cls.(key) + 1;
end;;

C2Thm2 := function(P, M, N, D)
  local hom, Q, a, e2, j, y, cj;
  hom := NaturalHomomorphismByNormalSubgroup(P, D); Q := Image(hom);
  a := First(Image(hom, N), q -> Order(q) = 4);
  e2 := Filtered(PreImagesSet(hom, [a^2]), x -> true);
  j := Minimum(List(e2, x -> Log(Order(x), 2)));
  cj := X -> Number(X, x -> x^(2^j) = One(P));
  return cj(M) <> cj(N);
end;;

C2Test := function(S, label)
  local P, c, maxs, Ns, X, Y, N, Ms, M, D, invN, sep, mv, tD, dab, i, a, sizePd, key;
  P := SylowSubgroup(S, 2);
  if Index(S, P) <> 3 or not IsNormal(S, P) then return; fi;
  c := First(GeneratorsOfGroup(SylowSubgroup(S, 3)), x -> Order(x) = 3);
  if c = fail or RankPGroup(P) < 3 then return; fi;
  sizePd := Size(DerivedSubgroup(P));
  maxs := MaximalSubgroupClassReps(P);
  Ns := [];
  for X in maxs do
    Y := X^c;
    if Y <> X then
      N := Intersection(X, Y);
      if IsSubset(X^(c^2), N) and not ForAny(Ns, n -> n = N) then Add(Ns, N); fi;
    fi;
  od;
  Ms := fail;
  for N in Ns do
    if IsAbelian(N) or Size(DerivedSubgroup(N)) >= sizePd or Size(DerivedSubgroup(N)) < 4 then continue; fi;
    if Ms = fail then Ms := R5KernelsC4(P); fi;
    invN := [];
    for M in Ms do
      if Size(ClosureGroup(M, N)) <> Size(P) then continue; fi;
      C2.pairs := C2.pairs + 1;
      D := Intersection(M, N);
      mv := M^c <> M; tD := D^c = D; dab := IsAbelian(D);
      sep := 10;
      for i in [1..9] do
        if not IsBound(invN[i]) then invN[i] := R5Inv(N, i); fi;
        a := R5Inv(M, i);
        if a <> invN[i] then sep := i; break; fi;
      od;
      C2.sep[sep] := C2.sep[sep] + 1;
      key := Concatenation("mv", String(mv), "_tD", String(tD), "_Dab", String(dab), "_sep", String(sep));
      C2Bump(key);
      if not mv and dab then
        C2.thm2[1] := C2.thm2[1] + 1;
        if C2Thm2(P, M, N, D) then C2.thm2[2] := C2.thm2[2] + 1; fi;
      fi;
      Print("PAIR ", label, " moved=", mv, " tauD=", tD, " Dab=", dab, " sep=", sep, " M=",
            R5Inv(M, Minimum(sep, 9)), " N=", invN[Minimum(sep, 9)], "\n");
      if sep = 10 then
        Print("KEYMATCH ", label, " iso=", IsomorphismGroups(M, N) <> fail, "\n");
      fi;
    od;
  od;
end;;

C2Family := function(H, hname, u, ids, maxAut, maxHoms)
  local i, U, A, homs, hom, S, cnt;
  for i in ids do
    U := SmallGroup(u, i);
    A := AutomorphismGroup(U);
    if Size(A) mod 3 <> 0 or Size(A) > maxAut then continue; fi;
    homs := AllHomomorphismClasses(H, A);
    cnt := 0;
    for hom in homs{[1..Minimum(maxHoms, Length(homs))]} do
      S := Image(IsomorphismPcGroup(SemidirectProduct(H, hom, U)));
      C2Test(S, [hname, u, i, cnt]);
      cnt := cnt + 1;
    od;
    Print("DONE ", hname, " U=", [u, i], " homs=", Length(homs), " tested=", cnt, " pairs=", C2.pairs,
          " sep=", C2.sep, " thm2=", C2.thm2, "\n");
  od;
end;;
