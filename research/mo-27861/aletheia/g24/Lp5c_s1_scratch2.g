Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

S1Omega1Abelian := function(Z, p)
  local gens;
  gens := List(IndependentGeneratorsOfAbelianGroup(Z), g -> g^(Order(g)/p));
  return Subgroup(Z, Concatenation([One(Z)], gens));
end;

S1ElAbRank := function(G)
  local p, best, dfs;
  if Size(G) = 1 then return 0; fi;
  p := PrimePGroup(G);
  best := 0;
  dfs := function(E)
    local C, E2, r, cls, np, bound, done, x, F, cl;
    repeat
      C := Centralizer(G, E);
      E2 := S1Omega1Abelian(Center(C), p);
      if Size(E2) = Size(E) then break; fi;
      E := E2;
    until false;
    r := LogInt(Size(E), p);
    if r > best then best := r; fi;
    cls := Filtered(ConjugacyClasses(C), cl -> Order(Representative(cl)) = p);
    np := 1 + Sum(cls, Size);
    # (xe)^p = x^p for e in the central elementary abelian E, so the p-elements
    # of C form whole E-cosets and |F/E| <= np/|E| for every el. ab. F >= E in C.
    bound := r + LogInt(np / Size(E), p);
    if bound <= best then return; fi;
    cls := Filtered(cls, cl -> not Representative(cl) in E);
    SortBy(cls, Size);
    done := [];
    for cl in cls do
      x := Representative(cl);
      if not ForAny(done, D -> x in D) then
        F := ClosureGroup(E, x);
        Add(done, F);
        dfs(F);
        if best >= bound then return; fi;
      fi;
    od;
  end;
  dfs(TrivialSubgroup(G));
  return best;
end;
S1HasElAbNormalCyclicQuot := function(P)
  return ForAny(NormalSubgroups(P), N -> IsElementaryAbelian(N) and IsCyclic(P/N));
end;

S1NoAbelianDirectFactor := function(P)
  return not ForAny(DirectFactorsOfGroup(P), F -> IsAbelian(F) and Size(F) > 1);
end;

S1MaxNormalElAb := function(G)
  local p, N, C, hom, Q, Zq, z, x, grew;
  p := PrimePGroup(G);
  N := S1Omega1Abelian(Center(G), p);
  repeat
    grew := false;
    C := Centralizer(G, N);
    hom := NaturalHomomorphismByNormalSubgroup(G, N);
    Q := Image(hom);
    Zq := Intersection(Center(Q), Image(hom, C));
    for z in Elements(S1Omega1Abelian(Zq, p)) do
      x := PreImagesRepresentative(hom, z);
      if x <> One(G) and x^p = One(G) then
        N := ClosureGroup(N, x); grew := true; break;
      fi;
    od;
  until not grew;
  return N;
end;

for id in [[256,328]] do
  t := Runtime();
  P := SmallGroup(id);
  A := AutSucc(P); Print("A t=", Runtime()-t, "\n");
  Print("aP=", S1ElAbRank(P), " t=", Runtime()-t, "\n");
  Print("aA=", S1ElAbRank(A), " t=", Runtime()-t, "\n");
  B := AutSucc(A); Print("B t=", Runtime()-t, "\n");
  N := S1MaxNormalElAb(B); Print("rankN=", LogInt(Size(N),2), " t=", Runtime()-t, "\n");
  Q := B/N; Print("|Q|=", Size(Q), "\n");
  Print("aQ=", S1ElAbRank(Q), " t=", Runtime()-t, "\n");
od;
QUIT_GAP(0);