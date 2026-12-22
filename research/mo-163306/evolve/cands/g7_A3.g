Candidate := function()
  local G;
  G := SmallGroup(128,696);
  return DirectProduct(G, CyclicGroup(IsPcGroup, 4));
end;
