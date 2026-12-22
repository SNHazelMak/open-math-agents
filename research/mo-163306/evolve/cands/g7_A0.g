Candidate := function()
  local Q, C;
  Q := SmallGroup(128,696);
  C := AbelianPcpGroup([8]);
  return Image(IsomorphismPcGroup(DirectProduct(Q,C)));
end;
