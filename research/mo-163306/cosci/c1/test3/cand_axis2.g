# The abelian-maximal containment branch, with |N'|=16.
Candidate:=function()
  local base,rot,inv,f;
  base:=AbelianGroup(IsPcGroup,[4,4,2]);
  rot:=CyclicGroup(IsPcGroup,32); inv:=GroupHomomorphismByFunction(rot,rot,z->z^-1);
  f:=GroupHomomorphismByImages(base,Group([inv]),IndependentGeneratorsOfAbelianGroup(base),
    List(IndependentGeneratorsOfAbelianGroup(base),g->inv^(Order(g)/2-1)));
  return SemidirectProduct(base,f,rot);
end;;
