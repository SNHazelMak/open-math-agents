# Lnd4a_check1: two-lap (two-level) iteration of the step E -> E+ along successor
# chains P0 -> P1 = T_Q(P0) -> P2 = T_Q(P1) over class-3 bases Q of order 16, 32, 81,
# starting from E0 = <v>, v of order p in ker pi0 cap Z(P0).  Checks at every level:
# admissibility of E_k, exact order |E+| = |E||V|^d/|E cap V|, the bound
# |E_k| >= p^(1+k(d-1)) (when every V_j <> 1), ker pi_k <> 1, and (small cases) the
# Lnd3b inequality |V| m_p(pi+) >= |V|^d m_p(pi).  Plus d=1 controls.
Read("../screenlib.g");;
ScreenSelfTest();
Read("Lnd4a_lib.g");;
SizeScreen([195,100]);;

ToNice := function(X, r)   # replace (X,r) by an isomorphic pc/perm group cover
  local iso, Y;
  if IsSolvableGroup(X) then iso := IsomorphismPcGroup(X);
  else iso := SmallerDegreePermutationRepresentation(X); fi;
  Y := Image(iso);
  return rec(X := Y, r := CompositionMapping(r, InverseGeneralMapping(iso)), iso := iso);
end;

Chain := function(P, pi, p, levels, tag)
  local E, k, sd, B, nice, row, Q, mp0, mp1, ok, bnd, allV;
  Q := Image(pi);
  sd := L4Succ(P, pi, p);
  E := Subgroup(P, [First(AsList(sd.V), x -> x <> One(P))]);
  row := [tag, IdGroup(P), IdGroup(Q), NilpotencyClassOfGroup(Q), sd.d];
  allV := true; ok := true;
  for k in [0..levels-1] do
    if k > 0 then sd := L4Succ(P, pi, p); fi;
    if Size(sd.N) = 1 then Error("trivial kernel"); fi;
    if Size(sd.V) = 1 then allV := false; fi;
    bnd := p^(1 + k*(sd.d-1));
    if allV and Size(E) < bnd then ok := false; fi;
    if Size(sd.N) <= 64 and Size(sd.R) <= 64 then
      mp0 := L4mp(P, pi, p, Q);
    else mp0 := "-"; fi;
    B := L4Step(P, pi, p, sd, E);
    if IsInt(mp0) then
      mp1 := L4mp(sd.T, sd.rho, p, Q);
      if Size(sd.V) * mp1 < Size(sd.V)^sd.d * mp0 then Error("Lnd3b inequality"); fi;
    else mp1 := "-"; fi;
    Add(row, [k, Size(P), Size(sd.N), Size(sd.V), Size(E), bnd, mp0, Size(sd.T), Size(B), mp1]);
    nice := ToNice(sd.T, sd.rho);
    P := nice.X; pi := nice.r; E := Image(nice.iso, B);
  od;
  # final level: admissibility of the transported E and lower bound
  if not L4Adm(P, pi, E, p, Q) then Error("final adm"); fi;
  bnd := p^(1 + levels*(sd.d-1));
  if allV and Size(E) < bnd then ok := false; fi;
  Add(row, [levels, Size(P), Size(Kernel(pi)), Size(E), bnd, allV]);
  Add(row, ok);
  Print(row, "\n");
  return ok;
end;

SPECS := [[16,7,2,2,2],[16,8,2,2,2],[16,9,2,2,2],[32,6,2,1,2],[32,7,2,1,1],[32,8,2,1,1],[32,43,2,1,1],[32,44,2,1,1]];;
CoversOver := function(Q, p, maxn)   # NONDIRECT covers |P| = p|Q| with central kernel
  local res, P, N, hom, n, idQ, i;
  res := []; idQ := IdGroup(Q);
  n := NrSmallGroups(p*Size(Q));
  for i in [1..n] do
    P := SmallGroup(p*Size(Q), i);
    if NilpotencyClassOfGroup(P) < NilpotencyClassOfGroup(Q) then continue; fi;
    for N in Filtered(NormalSubgroups(Centre(P)), x -> Size(x) = p) do
      if IdGroup(FactorGroup(P, N)) = idQ and not U2IsDirect(P, N) then
        hom := U2Cover(P, N, Q);
        if hom <> fail then Add(res, [P, hom]); break; fi;
      fi;
    od;
    if Length(res) >= maxn then break; fi;
  od;
  return res;
end;

all := true;; cnt := 0;;
for spec in SPECS do
  Q := SmallGroup(spec[1], spec[2]); p := spec[3];
  if NilpotencyClassOfGroup(Q) < 3 then Print("skip class<3 ", spec, "\n"); continue; fi;
  for c in CoversOver(Q, p, spec[4]) do
    cnt := cnt + 1;
    all := all and Chain(c[1], c[2], p, spec[5], Concatenation("Q", String(spec{[1,2]})));
  od;
od;
Print("chains tested: ", cnt, "  all bounds hold: ", all, "\n");Print("d=1 controls:\n");
for spec in [[8,1,2],[8,2,2]] do
  P := SmallGroup(spec[1], spec[2]); p := spec[3];
  N := First(NormalSubgroups(P), x -> Size(x) = p and IsCyclic(FactorGroup(P, x)));
  pi := NaturalHomomorphismByNormalSubgroup(P, N);
  Chain(P, pi, p, 2, Concatenation("ctrl", String(spec{[1,2]})));
od;
Print("DONE\n");
QUIT;
