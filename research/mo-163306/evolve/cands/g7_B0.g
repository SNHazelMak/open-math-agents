# Lift the nearest Case2 miss (SG(128,696)) by a central C8 factor.
Candidate := function()
  local EvH, EvC;
  EvH := SmallGroup(128,696);
  EvC := CyclicGroup(8);
  return Image(IsomorphismPcGroup(DirectProduct(EvH,EvC)));
end;
