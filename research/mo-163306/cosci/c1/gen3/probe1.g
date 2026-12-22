SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Probe Case-2 M~N configurations at small order.
# Questions:
#  (1) Is N the unique maximal subgroup of G_v isomorphic to N?
#  (2) Do the three line-squares s(v)=u_v^2 Phi(N) span a 2-flat, and how often are they equal?
#  (3) Is Z(P) <= D? Is C_P(M)=Z(M)? Is C_P(N)=Z(N)?
#  (4) Among maximal subgroups of G_v, is N separated by abelian invariants?

AbInv := function(H)
  return AbelianInvariants(H);
end;;

Probe := function(n)
  local id, P, Phi, Ns, Ms, N, M, D, K, hN, Gs, G, maxs, types, ntype, uniq, notuniq,
        zInD, zNot, cpm, cpmFail, cpn, cpnFail, sqSpan, sqEq, sqData, u, s, S, key,
        case2, mn, t, gens, v, squares, phiN, ainvSep, ainvFail, gId, nId, hist, k;
  case2 := 0; uniq := 0; notuniq := 0; zInD := 0; zNot := 0;
  cpm := 0; cpmFail := 0; cpn := 0; cpnFail := 0;
  sqEq := 0; ainvSep := 0; ainvFail := 0;
  hist := rec();
  for id in [1..NumberSmallGroups(n)] do
    P := SmallGroup(n, id);
    Phi := FrattiniSubgroup(P);
    Ms := List(GQuotients(P, CyclicGroup(4)), Kernel);
    if Ms = [] then continue; fi;
    Ns := List(GQuotients(P, ElementaryAbelianGroup(4)), Kernel);
    for N in Ns do
      if not IsSubgroup(N, Phi) then continue; fi;
      nId := IdGroup(N);
      hN := NaturalHomomorphismByNormalSubgroup(P, N);
      Gs := List(MaximalSubgroups(Image(hN)), S -> PreImage(hN, S));
      for M in Ms do
        if M = N or Size(M) <> Size(N) then continue; fi;
        if IdGroup(M) <> nId then continue; fi;
        D := Intersection(M, N);
        K := ClosureGroup(M, Phi);
        if IsSubgroup(K, N) then continue; fi; # Case 1
        if ClosureGroup(M, N) <> P then continue; fi;
        case2 := case2 + 1;
        # Z(P) vs D
        if IsSubgroup(D, Centre(P)) then zInD := zInD + 1; else zNot := zNot + 1; fi;
        if Centralizer(P, M) = Centre(M) then cpm := cpm + 1; else cpmFail := cpmFail + 1; fi;
        if Centralizer(P, N) = Centre(N) then cpn := cpn + 1; else cpnFail := cpnFail + 1; fi;
        # uniqueness of N as maximal of its type inside each G
        phiN := FrattiniSubgroup(N);
        hPhi := NaturalHomomorphismByNormalSubgroup(P, phiN);
        squares := [];
        for G in Gs do
          maxs := MaximalSubgroups(G);
          types := List(maxs, H -> IdGroup(H));
          if Number(types, t -> t = nId) = 1 then uniq := uniq + 1; else notuniq := notuniq + 1; fi;
          # abelian-invariant separation
          ntype := AbelianInvariants(N);
          if Number(maxs, H -> AbelianInvariants(H) = ntype) = 1 then
            ainvSep := ainvSep + 1;
          else
            ainvFail := ainvFail + 1;
          fi;
          # a lift of the outer involution: element of G not in N, its square mod Phi(N)
          u := First(GeneratorsOfGroup(G), x -> not x in N);
          if u = fail then
            u := First(AsList(G), x -> not x in N);
          fi;
          Add(squares, Image(hPhi, u^2));
        od;
        S := Set(squares);
        if Length(S) = 1 then sqEq := sqEq + 1; fi;
        key := Concatenation("span", String(Length(S)));
        if IsBound(hist.(key)) then hist.(key) := hist.(key) + 1; else hist.(key) := 1; fi;
      od;
    od;
  od;
  Print("ORDER ", n, " case2MeqN=", case2,
        " Z<=D ", zInD, " Znot ", zNot,
        " CpM=ZM ", cpm, " fail ", cpmFail,
        " CpN=ZN ", cpn, " fail ", cpnFail, "\n");
  Print("  N-unique-as-max-Id ", uniq, " not ", notuniq,
        " N-unique-abinv ", ainvSep, " not ", ainvFail,
        " squares-equal ", sqEq, " hist ");
  for k in RecNames(hist) do Print(k, "=", hist.(k), " "); od;
  Print("\n");
end;;

Probe(32);
Probe(64);
QUIT;
