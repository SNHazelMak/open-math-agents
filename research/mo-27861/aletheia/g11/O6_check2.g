# Sanity check of the lemmas actually used in the proof.
# For every maximal-class group in the listed orders:
#   |Z|=p, Z <= G', G/G' = C_p^2, |Z(G/Z)|=p when n>=4,
#   the central automorphisms alpha_f(g)=g*f(g), f in Hom(G/G',Z),
#   form a subgroup C of order p^2 meeting Inn in order p,
#   and if |G|>=p^4 then Aut(G) is not a maximal-class p-group.
# If Aut is a p-group, C is checked to be normal in Aut.

LogTo("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g11/O6_check2.out");
Print("GAP ", GAPInfo.Version, "\n");

IsCentralOnGenerators := function(G, alpha)
  local g, z;
  z := Centre(G);
  for g in GeneratorsOfGroup(G) do
    if not Image(alpha, g) * g^-1 in z then
      return false;
    fi;
  od;
  return true;
end;

CheckOne := function(G)
  local p, n, Z, A, C, inn, inter, bad, s, gensA, beta, conj, a;
  p := PrimePGroup(G);
  n := LogInt(Size(G), p);
  bad := 0;
  Z := Centre(G);
  if Size(Z) <> p or not IsSubgroup(DerivedSubgroup(G), Z) then
    Print("FAIL centre ", IdGroup(G), " |Z|=", Size(Z), "\n");
    bad := bad + 1;
  fi;
  if AbelianInvariants(G / DerivedSubgroup(G)) <> [p, p] then
    Print("FAIL abelianization ", IdGroup(G), " ",
          AbelianInvariants(G / DerivedSubgroup(G)), "\n");
    bad := bad + 1;
  fi;
  if n >= 4 and Size(Centre(G / Z)) <> p then
    Print("FAIL |Z(G/Z)| ", IdGroup(G), " ", Size(Centre(G / Z)), "\n");
    bad := bad + 1;
  fi;
  A := AutomorphismGroup(G);
  C := Filtered(Elements(A), alpha -> IsCentralOnGenerators(G, alpha));
  if Length(C) <> p^2 or not IsGroup(Group(C)) then
    Print("FAIL |C| ", IdGroup(G), " ", Length(C), "\n");
    bad := bad + 1;
  fi;
  inn := InnerAutomorphismsAutomorphismGroup(A);
  inter := Number(C, alpha -> alpha in inn);
  # Order p^3 has class 2, so Z_2=G and |C cap Inn|=p^2. The strict
  # intersection p used for |G|>=p^4 is checked only in that range.
  if n = 3 and inter <> p^2 then
    Print("FAIL |C cap Inn| order p^3 ", IdGroup(G), " ", inter, "\n");
    bad := bad + 1;
  elif n >= 4 and inter <> p then
    Print("FAIL |C cap Inn| ", IdGroup(G), " ", inter, "\n");
    bad := bad + 1;
  fi;
  if IsPGroup(A) then
    gensA := GeneratorsOfGroup(A);
    for beta in gensA do
      for a in C do
        conj := beta^-1 * a * beta;
        if not conj in C then
          Print("FAIL C not normal ", IdGroup(G), "\n");
          bad := bad + 1;
          break;
        fi;
      od;
    od;
  fi;
  s := Size(A);
  if n >= 4 and IsPGroup(A) and s > 1 and
     NilpotencyClassOfGroup(A) = LogInt(s, p) - 1 then
    Print("FAIL Aut maximal class ", IdGroup(G), " |Aut|=", s, "\n");
    bad := bad + 1;
  fi;
  return bad;
end;

bad := 0;
count := 0;
for pair in [[2, 3], [2, 4], [2, 5], [2, 6], [2, 7],
             [3, 3], [3, 4], [3, 5],
             [5, 3], [5, 4],
             [7, 3]] do
  p := pair[1];
  n := pair[2];
  hit := 0;
  for i in [1 .. NrSmallGroups(p^n)] do
    G := SmallGroup(p^n, i);
    if IsAbelian(G) or NilpotencyClassOfGroup(G) <> n - 1 then
      continue;
    fi;
    hit := hit + 1;
    count := count + 1;
    bad := bad + CheckOne(G);
  od;
  Print("checked p=", p, " n=", n, " maximal-class=", hit, " bad_so_far=", bad, "\n");
od;
Print("total=", count, " bad=", bad, "\n");
Print("CHECK2_DONE\n");
QUIT;
