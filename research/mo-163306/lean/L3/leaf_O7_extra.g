SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# N1 needs H in the CD lattice of G. Without that, m(H) may exceed |H||Z(H)|,
# and a CD member of H need not be a CD member of G.
CDData := function(G)
  local subs, wts, m, mem;
  subs := List(ConjugacyClassesSubgroups(G), Representative);
  subs := Concatenation(List(subs, S -> AsList(ConjugacyClassSubgroups(G, S))));
  wts := List(subs, A -> Size(A) * Size(Centralizer(G, A)));
  m := Maximum(wts);
  mem := subs{Filtered([1..Length(subs)], i -> wts[i] = m)};
  return rec(m := m, mem := mem, wts := wts, subs := subs);
end;;

# D8: |G||Z(G)| = 16, but m(G) is larger if an abelian subgroup has bigger weight.
G := SmallGroup(8, 3); # D8
cd := CDData(G);
Print("D8 m(G)=", cd.m, " |G||Z|=", Size(G)*Size(Centre(G)), "\n");

# Search order 32 for an index-2 H with |H||C_G(H)| < m(G) and some A in CD(H)
# not attaining m(G) in G. Also record whether m(H) > |H||Z(H)|.
found := 0;
for id in [1..NrSmallGroups(32)] do
  G := SmallGroup(32, id);
  cd := CDData(G);
  for H in MaximalSubgroups(G) do
    if Index(G, H) <> 2 then continue; fi;
    wH := Size(H) * Size(Centralizer(G, H));
    if wH = cd.m then continue; fi;
    cdH := CDData(H);
    if cdH.m > Size(H) * Size(Centre(H)) then
      bad := Filtered(cdH.mem, A -> Size(A) * Size(Centralizer(G, A)) < cd.m);
      if Length(bad) > 0 then
        found := found + 1;
        if found = 1 then
          Print("counterex SmallGroup(32,", id, ") |H|=", Size(H),
                " w_G(H)=", wH, " m(G)=", cd.m,
                " m(H)=", cdH.m, " |H||Z(H)|=", Size(H)*Size(Centre(H)),
                " noninherited=", Length(bad), "\n");
        fi;
      fi;
    fi;
  od;
od;
Print("index2-nonmember inheritance failures found: ", found, "\n");

# N2 algebraic identity: if w is central of order 2 and h centralizes C,
# then [C x <w>, N] = [C, N] = [C, N<h>], and (C x <w>)^2 = C^2.
# Build C = C4, w central order 2, N = C x <w> x C2, h acting trivially on C.
C := CyclicGroup(4);
w := CyclicGroup(2);
N0 := DirectProduct(C, w);
# adjoin an element h of order 2 centralizing the C factor and swapping nothing.
# Just check the identity inside a direct product N = C4 x C2 x C2, with w the second factor.
N := DirectProduct(CyclicGroup(4), CyclicGroup(2), CyclicGroup(2));
gens := GeneratorsOfGroup(N);
cgen := gens[1];
ext := Filtered(gens, g -> Order(g) = 2 and not g in Subgroup(N, [cgen]));
wgen := ext[1];
hgen := ext[2];
CC := Subgroup(N, [cgen]);
WW := Subgroup(N, [wgen]);
KN := Subgroup(N, [cgen, wgen]);
Print("w in Z: ", wgen in Centre(N), " |KN|=", Size(KN),
      " |C||W|=", Size(CC) * Size(WW), "\n");
Print("comm KN=comm C: ", CommutatorSubgroup(KN, N) = CommutatorSubgroup(CC, N), "\n");
Gi := Subgroup(N, [cgen, wgen, hgen]);
Print("comm C with Gi = comm C with N: ",
      CommutatorSubgroup(CC, Gi) = CommutatorSubgroup(CC, N), "\n");
sqKN := Subgroup(N, List(KN, x -> x^2));
sqC := Subgroup(N, List(CC, x -> x^2));
Print("squares KN = squares C: ", sqKN = sqC, "\n");
if not (wgen in Centre(N) and Size(KN) = Size(CC) * Size(WW)
        and CommutatorSubgroup(KN, N) = CommutatorSubgroup(CC, N)
        and CommutatorSubgroup(CC, Gi) = CommutatorSubgroup(CC, N)
        and sqKN = sqC) then
  Error("N2 model identity failed");
fi;
Print("N2 identities on C4 x C2 x C2: ok\n");
QUIT;
