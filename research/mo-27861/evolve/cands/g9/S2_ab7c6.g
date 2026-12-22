# (C49 x C7) rtimes C6, an order-6 auto whose fixed subgroup has order 7.
# Unlike C49 x D10 this centre is not a direct factor (|D| = 49). A pre-scan
# gave |G| = 2058, |Z| = 7, |Aut| = 12348, |Z(Aut)| = 6, a possible dip.
BuildAb := function(p, hord, nfix)
  local Q, A, g;
  Q := DirectProduct(CyclicGroup(p^2), CyclicGroup(p));
  A := AutomorphismGroup(Q);
  g := First(AsList(A), x -> Order(x) = hord and
    Number(AsList(Q), y -> Image(x, y) = y) = nfix);
  return SemidirectProduct(Group(g), Q);
end;
CAND := BuildAb(7, 6, 7);
