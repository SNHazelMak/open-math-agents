# Jacobi groups H(Z/n) : S with S <= SL(2,Z/n), realised as subgroups of the
# stabiliser of e1 in Sp(4,Z/n); basis (e1,e2,f2,f1), w(e1,f1) = w(e2,f2) = 1.
S1JacH := function(n)
  local R, o, J, all, t, M;
  R := Integers mod n; o := One(R);
  J := [[0,0,0,1],[0,0,1,0],[0,-1,0,0],[-1,0,0,0]] * o;
  all := [];
  for t in Tuples([0 .. n - 1], 5) do
    M := [[1, 0, 0, 0], [t[1], 1, 0, 0], [t[2], 0, 1, 0], [t[3], t[4], t[5], 1]] * o;
    if M * J * TransposedMat(M) = J then Add(all, M); fi;
  od;
  return all;
end;
S1Block := function(n, g)
  local o;
  o := One(Integers mod n);
  return [[1, 0, 0, 0], [0, Int(g[1][1]), Int(g[1][2]), 0], [0, Int(g[2][1]), Int(g[2][2]), 0], [0, 0, 0, 1]] * o;
end;
S1SL2 := function(n)
  local o, all, g;
  o := One(Integers mod n);
  all := Filtered(Tuples([0 .. n - 1], 4), g -> (g[1] * g[4] - g[2] * g[3]) mod n = 1);
  return Group(List(all, g -> [[g[1], g[2]], [g[3], g[4]]] * o));
end;
# S given by IdGroup id inside SL(2,Z/n) (first conjugacy class found), or the whole SL2 if id = fail
S1Jacobi := function(n, id)
  local SL, S, cl, Hg;
  SL := S1SL2(n);
  if id = fail then S := SL;
  else
    cl := Filtered(List(ConjugacyClassesSubgroups(SL), Representative),
                   U -> Size(U) = id[1] and IdGroup(U) = id);
    S := cl[1];
  fi;
  Hg := S1JacH(n);
  return Group(Concatenation(Hg, List(GeneratorsOfGroup(S), g -> S1Block(n, g))));
end;

CAND := Image(IsomorphismPermGroup(S1Jacobi(9, [12,1])));
CAND := Group(SmallGeneratingSet(CAND));

