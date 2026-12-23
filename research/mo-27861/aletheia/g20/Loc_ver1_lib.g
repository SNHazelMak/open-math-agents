Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
ScreenSelfTest();

# rank >= r elementary abelian subgroup test in a p-group K (recursive on centralizers)
HasEARank := function(K, p, r)
  local cl, x, C, rec_;
  rec_ := function(H, S, r)
    # H = centralizer of S (S elementary abelian already chosen), look for x of order p in H outside S
    local cl, x, S2;
    if r = 0 then return true; fi;
    for cl in ConjugacyClasses(H) do
      x := Representative(cl);
      if Order(x) = p and not x in S then
        S2 := ClosureGroup(S, x);
        if rec_(Centralizer(H, x), S2, r-1) then return true; fi;
      fi;
    od;
    return false;
  end;
  return rec_(K, TrivialSubgroup(K), r);
end;;

# kernel K of Aut(T) on V=T/Phi and on W=Omega1(Z(T)), as a pc group; returns [Aut pc, K]
VWKernel := function(T)
  local p, Araw, iso, A, F, nat, Vel, Wel, pts, gens, perms, a, act, hom;
  p := PrimePGroup(T);
  Araw := AutomorphismGroup(T);
  if IsSolvableGroup(Araw) then iso := IsomorphismPcGroup(Araw); else iso := IsomorphismPermGroup(Araw); fi;
  A := Image(iso);
  F := FrattiniSubgroup(T);
  nat := NaturalHomomorphismByNormalSubgroup(T, F);
  Vel := Elements(Image(nat));
  Wel := Filtered(Elements(Centre(T)), z -> IsOne(z^p));
  gens := GeneratorsOfGroup(A);
  perms := [];
  for a in gens do
    act := PreImagesRepresentative(iso, a);
    Add(perms, PermList(Concatenation(
      List(Vel, v -> Position(Vel, Image(nat, Image(act, PreImagesRepresentative(nat, v))))),
      List(Wel, w -> Length(Vel) + Position(Wel, Image(act, w))))));
  od;
  hom := GroupHomomorphismByImages(A, Group(perms, ()), AsList(gens), perms);
  if hom = fail then Error("hom"); fi;
  return [A, Kernel(hom)];
end;;

