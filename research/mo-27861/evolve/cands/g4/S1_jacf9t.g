# Same Jacobi construction over the field F9: H(F9) : SL(2,3), SL(2,3) < SL(2,9)
S1JacF := function(q)
  local F, el, o, J, all, t, M, SLq, cl, S;
  F := GF(q); el := AsList(F); o := One(F);
  J := [[0,0,0,1],[0,0,1,0],[0,-1,0,0],[-1,0,0,0]] * o;
  all := [];
  for t in Tuples(el, 5) do
    M := [[o, 0*o, 0*o, 0*o], [t[1], o, 0*o, 0*o], [t[2], 0*o, o, 0*o], [t[3], t[4], t[5], o]];
    if M * J * TransposedMat(M) = J then Add(all, M); fi;
  od;
  SLq := SpecialLinearGroup(2, q);
  cl := Filtered(List(ConjugacyClassesSubgroups(SLq), Representative), U -> Size(U) = 24 and IdGroup(U) = [24, 3]);
  S := cl[1];
  return Group(Concatenation(all, List(GeneratorsOfGroup(S), g ->
    [[o, 0*o, 0*o, 0*o], [0*o, g[1][1], g[1][2], 0*o], [0*o, g[2][1], g[2][2], 0*o], [0*o, 0*o, 0*o, o]])));
end;
CAND := Image(IsomorphismPermGroup(S1JacF(9)));
CAND := Group(SmallGeneratingSet(CAND));

