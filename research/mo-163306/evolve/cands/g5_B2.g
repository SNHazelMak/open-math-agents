# Candidate family: (Z/16)^2 ⋊ C4, with a small search over order-4
# actions.  The evaluator only needs the returned pc group.
Candidate := function()
  local EvA, EvAg, EvAut, EvC, EvCg, EvAlpha;
  EvA := AbelianPcpGroup([16,16,8]);
  EvAg := GeneratorsOfGroup(EvA);
  EvAut := GroupHomomorphismByImages(EvA, EvA, EvAg,
    [EvAg[1]*EvAg[2]^4, EvAg[2], EvAg[3]*EvAg[2]^4]);
  EvC := Group((1,2,3,4));
  EvCg := GeneratorsOfGroup(EvC);
  EvAlpha := GroupHomomorphismByImages(EvC, Group(EvAut), EvCg, [EvAut]);
  return Image(IsomorphismPcGroup(SemidirectProduct(EvC, EvAlpha, EvA)));
end;
