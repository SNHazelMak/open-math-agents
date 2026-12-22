# Use the quaternion factor to make the three designated overgroups isomorphic.
Candidate := function()
  return DirectProduct(QuaternionGroup(IsPcGroup,8),SmallGroup(64,111));
end;
