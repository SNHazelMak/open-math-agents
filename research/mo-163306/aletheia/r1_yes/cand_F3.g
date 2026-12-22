# Family F3: twisted triple fibre product of P0 = SmallGroup(32,2) over V = P0/Phi(P0) = C2^2... (first N0)
# P = {(p1,p2,p3) : pi(p2) = s pi(p1), pi(p3) = s^2 pi(p1)}, s of order 3; the cyclic shift permutes the G's.
Candidate := function()
  local P0, N0, pi, V, bv, sv, D3, e, lift, gens, n, v, P;
  P0 := SmallGroup(32, 2);
  N0 := First(NormalSubgroups(P0), X -> Index(P0, X) = 4 and IsSubset(X, FrattiniSubgroup(P0))
              and IsElementaryAbelian(P0 / X));
  pi := NaturalHomomorphismByNormalSubgroup(P0, N0);
  V := Image(pi); bv := Pcgs(V);
  sv := function(x) local ex; ex := ExponentsOfPcElement(bv, x);
        return bv[2]^ex[1] * (bv[1]*bv[2])^ex[2]; end;
  D3 := DirectProduct(P0, P0, P0);
  e := List([1..3], i -> Embedding(D3, i));
  lift := x -> PreImagesRepresentative(pi, x);
  gens := [];
  for n in GeneratorsOfGroup(N0) do Append(gens, List(e, f -> Image(f, n))); od;
  for v in bv do
    Add(gens, Image(e[1], lift(v)) * Image(e[2], lift(sv(v))) * Image(e[3], lift(sv(sv(v)))));
  od;
  P := Subgroup(D3, gens);
  return Image(IsomorphismPcGroup(P));
end;
