# Family F2 (sigma-symmetric, d(P)=3): P = class-5 2-quotient of
# < t,a,b | t^4, a^16 (sigma-orbit), a^t = w (sigma-orbit), w sigma(w) sigma^2(w) >,
# w = a^5 b^-1 a^-1 b^-1 a b^2, sigma: t->t, a->b, b->(ab)^-1.  G1 ~= G2 ~= G3 by sigma (Lemma 3).
Candidate := function()
  local F, g, t, a, b, sig, orb, w, R, Q, epi;
  F := FreeGroup("t", "a", "b");
  g := GeneratorsOfGroup(F); t := g[1]; a := g[2]; b := g[3];
  sig := GroupHomomorphismByImages(F, F, g, [t, b, (a*b)^-1]);
  orb := x -> [x, Image(sig, x), Image(sig, Image(sig, x))];
  w := a^5*b^-1*a^-1*b^-1*a*b^2;
  R := [t^4];
  Append(R, orb(a^16));
  Append(R, orb(t^-1*a*t*w^-1));
  Append(R, orb(w*Image(sig, w)*Image(sig, Image(sig, w))));
  Q := F / R;
  epi := EpimorphismPGroup(Q, 2, 5);
  return Image(epi);
end;
