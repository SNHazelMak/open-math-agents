# Class-4 sigma-cyclic nilpotent quotient: a->b->c->a, so the three overgroups of
# N = preimage of the fixed line in P/Phi are cycled. |P'| is cut toward 32 by power relations.
Candidate := function()
  local F, a, b, c, rels;
  F := FreeGroup("a", "b", "c");
  a := F.1; b := F.2; c := F.3;
  rels := [a^8, b^8, c^8,
           Comm(a, b)^2, Comm(b, c)^2, Comm(c, a)^2,
           Comm(a, Comm(a, b)) * Comm(b, Comm(b, c)) * Comm(c, Comm(c, a))];
  return Image(EpimorphismPGroup(F / rels, 2, 4));
end;
