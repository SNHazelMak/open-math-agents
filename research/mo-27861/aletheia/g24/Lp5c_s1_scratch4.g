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

# exact a(G) using a normal elementary abelian N:
# a(G) = max over el.ab. Fb <= G/N admitting an el.ab. lift X (XN = preimage H)
# of rank(Fb) + rank(C_N(H)), since X*C_N(H) is then el.ab. and every el.ab. F has
# F = X x (F cap N) with F cap N <= C_N(H).
S1Liftable := function(G, N, hom, Fb, p)
  local gens, Ns, cand, srch;
  gens := Pcgs(Fb);
  if Length(gens) = 0 then return true; fi;
  Ns := AsList(N);
  cand := List(gens, z -> Filtered(PreImagesRepresentative(hom, z) * Ns, y -> y^p = One(G)));
  if ForAny(cand, IsEmpty) then return false; fi;
  srch := function(i, chosen)
    local y;
    if i > Length(cand) then return true; fi;
    for y in cand[i] do
      if ForAll(chosen, c -> c*y = y*c) then
        if srch(i+1, Concatenation(chosen, [y])) then return true; fi;
      fi;
    od;
    return false;
  end;
  return srch(1, []);
end;

S1ElAbRankN := function(G)
  local p, N, hom, Q, data, cc, Fb, H, x;
  if Size(G) = 1 then return 0; fi;
  p := PrimePGroup(G);
  N := S1MaxNormalElAb(G);
  hom := NaturalHomomorphismByNormalSubgroup(G, N);
  Q := Image(hom);
  data := [];
  for cc in ConjugacyClassesSubgroups(Q) do
    Fb := Representative(cc);
    if IsElementaryAbelian(Fb) then
      H := PreImage(hom, Fb);
      Add(data, [LogInt(Size(Fb), p) + LogInt(Size(Intersection(N, Center(H))), p), Fb]);
    fi;
  od;
  SortBy(data, x -> -x[1]);
  for x in data do
    if Length(ComplementClassesRepresentatives(PreImage(hom, x[2]), N)) > 0 then return x[1]; fi;
  od;
  Error("unreachable");
end;

bad := 0;
for n in [32, 64] do
  for G in AllSmallGroups(n) do
    if S1ElAbRank(G) <> S1ElAbRankN(G) then Print("MISMATCH ", IdGroup(G), "\n"); bad := bad + 1; fi;
  od;
od;
for G in AllSmallGroups(81) do
  if S1ElAbRank(G) <> S1ElAbRankN(G) then Print("MISMATCH ", IdGroup(G), "\n"); bad := bad + 1; fi;
od;
Print("validation bad=", bad, "\n");
for id in [[256,328],[256,330],[512,871],[512,1714]] do
  t := Runtime();
  P := SmallGroup(id);
  A := AutSucc(P); 
  Print(id, " aP=", S1ElAbRankN(P), " aA=", S1ElAbRankN(A), " t=", Runtime()-t, "\n");
  B := AutSucc(A); 
  Print("  aB=", S1ElAbRankN(B), " t=", Runtime()-t, "\n");
od;
QUIT_GAP(0);