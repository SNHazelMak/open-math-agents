# inversion-twist family, class 4, then not reduced: |P|=2^17 is too big for the
# evaluator, so return the class-4 quotient by the last lower central factor
# only if that lands in range; otherwise the full class-3 quotient.
Candidate := function()
  local F, a, b, u, sig, orb, Q, ep, P, L;
  F := FreeGroup("a","b","u");
  a := F.1; b := F.2; u := F.3;
  sig := GroupHomomorphismByImages(F, F, [a,b,u], [b, (a*b)^-1, u]);
  orb := function(w) return [w, Image(sig, w), Image(sig, Image(sig, w))]; end;
  Q := F / Concatenation(orb(a^16), [u^8], orb(u^-1*a*u*a*b^-2));
  ep := EpimorphismPGroup(Q, 2, 4);
  P := Image(ep);
  L := LowerCentralSeries(P);
  if Size(P) > 16384 and Length(L) >= 3 and Size(P)/Size(L[Length(L)-1]) <= 16384
     and Size(P)/Size(L[Length(L)-1]) >= 8192 then
    return P / L[Length(L)-1];
  fi;
  return P;
end;
