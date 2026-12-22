M3_hol := function(p, a)
  local L, tr, mul;
  L := [0 .. p - 1];
  tr := PermList(List(L, x -> ((x + 1) mod p) + 1));
  mul := PermList(List(L, x -> ((a * x) mod p) + 1));
  return Group(tr, mul);
end;
CAND := DirectProduct(CyclicGroup(IsPermGroup, 2207), M3_hol(7, 3));
