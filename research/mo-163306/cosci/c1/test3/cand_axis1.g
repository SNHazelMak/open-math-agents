# The abelian-maximal noncontainment branch, with |N'|=16.
Candidate:=function()
  return DirectProduct(AbelianGroup(IsPcGroup,[4,4,2]),DihedralGroup(IsPcGroup,64));
end;;
