# Sylow 2-subgroup of GL_3(Z/4): kernel of reduction to GL_3(F_2) gives d(P)=3 structure.
Candidate := function()
  local R, G, S;
  R := ZmodnZ(4);
  G := GL(3, R);
  S := SylowSubgroup(G, 2);
  return Image(IsomorphismPcGroup(S));
end;
