# Rank-matched twist family. sigma cycles a,b and fixes u; u conjugates a to a*b^2.
# Full class-5 quotient has order 32768.
Candidate := function()
  local F, a, b, u, sig, orb, tw, Q, ep;
  F := FreeGroup("a","b","u");
  a := F.1; b := F.2; u := F.3;
  sig := GroupHomomorphismByImages(F, F, [a,b,u], [b, (a*b)^-1, u]);
  orb := function(w) return [w, Image(sig, w), Image(sig, Image(sig, w))]; end;
  tw := orb(u^-1*a*u*a^-1*b^-2);
  Q := F / Concatenation(orb(a^32), [u^32], tw);
  ep := EpimorphismPGroup(Q, 2, 5);
  return Image(ep);
end;

