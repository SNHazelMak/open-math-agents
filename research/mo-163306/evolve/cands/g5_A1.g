# sigma-symmetric 2-quotient of <a,b | a^8, b^8, (ab)^8, sigma-orbit of [[a,b],a,a]>,
# sigma: a -> b, b -> (ab)^-1 (order 3). Abelianization [8,8], exponent 8, class 4, |P| = 2^13.
Candidate := function()
  local F, a, b, sig, orb, rels, Q, c, P, best, c1, c2, w, L, lastSize;
  F := FreeGroup("a", "b");
  a := F.1;
  b := F.2;
  sig := GroupHomomorphismByImages(F, F, [b, (a*b)^-1]);
  orb := function(w)
    local L, k;
    L := [w];
    for k in [1, 2] do
      Add(L, Image(sig, L[Length(L)]));
    od;
    return L;
  end;
  c1 := Comm(Comm(a, b), a);
  c2 := Comm(Comm(a, b), b);
  rels := [a^8, b^8, (a*b)^8];
  rels := Concatenation(rels, orb(c1^2));
  rels := Concatenation(rels, orb(c2^2));
  Q := F / rels;
  best := fail;
  lastSize := 0;
  for c in [1 .. 10] do
    P := Range(EpimorphismPGroup(Q, 2, c));
    if Size(P) > 2^13 then
      break;
    fi;
    if Size(P) = lastSize then
      break;
    fi;
    lastSize := Size(P);
    best := P;
  od;
  return best;
end;
