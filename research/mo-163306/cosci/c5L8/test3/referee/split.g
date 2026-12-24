SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# H4.1 splitting: a central line outside Phi is a direct factor.
# Also the common-complement cancellation used in H4.7.

Split:=function()
  local g, z, m, comps, a, b, phi, f;
  g:=DirectProduct(SmallGroup(128,1019),CyclicGroup(2));
  phi:=FrattiniSubgroup(g);
  z:=Filtered(AsList(Centre(g)),u->Order(u)=2 and not u in phi);
  comps:=0;
  for a in z do
    m:=First(MaximalSubgroups(g),h->not a in h);
    Assert(0,m<>fail and IsNormal(g,m) and Intersection(m,Subgroup(g,[a]))=TrivialSubgroup(g));
    Assert(0,Size(ClosureGroup(m,a))=Size(g));
    comps:=comps+1;
  od;
  Print("central lines outside Phi ",Length(z)," each has a direct complement ",comps,"\n");
  # two such lines have a common maximal complement, hence equal quotients
  a:=z[1]; b:=z[2];
  f:=First(MaximalSubgroups(g),h->not a in h and not b in h);
  Assert(0,f<>fail);
  Assert(0,IdGroup(g/Subgroup(g,[a]))=IdGroup(f) and IdGroup(g/Subgroup(g,[b]))=IdGroup(f));
  Print("common complement quotients agree ",IdGroup(f),"\n");
end;;
Split();
QUIT;
