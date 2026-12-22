# Identify the quaternion involution with the first central involution of B.
Candidate := function()
  local A,B,z,T,eA,eB,Z;
  A := QuaternionGroup(IsPcGroup,8);
  B := SmallGroup(128,696);
  z := First(Centre(B),b -> Order(b)=2);
  T := DirectProduct(A,B); eA := Embedding(T,1); eB := Embedding(T,2);
  Z := Subgroup(T,[Image(eA,First(A,a -> Order(a)=2))*Image(eB,z)]);
  return Image(NaturalHomomorphismByNormalSubgroup(T,Z));
end;
