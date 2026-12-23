Candidate := function()
  local p0, iso, f0, old, F, g, h, rel, r, Q, epi, lf;
  Read("lean/L2/yes_leaf_O6/cand_11.g");
  p0:=O6Mark11()[1];
  iso:=IsomorphismFpGroup(p0);
  f0:=Range(iso);
  lf:=FreeGroupOfFpGroup(f0);
  old:=FreeGeneratorsOfFpGroup(f0);
  F:=FreeGroup(14);
  g:=GeneratorsOfGroup(F);
  h:=GroupHomomorphismByImages(lf,F,old,g{[1..13]});
  rel:=List(Filtered(RelatorsOfFpGroup(f0),r->r<>old[3]^2),r->Image(h,r));
  Add(rel,g[3]^2*g[14]^-1);
  Add(rel,g[14]^2);
  for r in g{[1..13]} do Add(rel,Comm(r,g[14])); od;
  Q:=F/rel;
  epi:=EpimorphismPGroup(Q,2,6);
  return Image(epi);
end;
