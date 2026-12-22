Candidate := function()
  local g6F,g6a,g6b,g6s,g6s2,g6c,g6u,g6v,g6w,g6t,g6r,g6bases,g6classes,
        g6best,g6bestscore,g6i,g6j,g6rels,g6P,g6phi,g6m,g6q,g6ai,g6sc,g6alt,
        g6R,g6I,g6gens,g6T;
  g6F := FreeGroup("a","b"); g6a := g6F.1; g6b := g6F.2;
  g6s := g6x -> MappedWord(g6x,[g6a,g6b],[g6b,(g6a*g6b)^-1]);
  g6s2 := g6x -> g6s(g6s(g6x));
  g6c := Comm(g6a,g6b); g6u := Comm(g6a,g6c); g6v := Comm(g6b,g6c);
  g6w := Comm(g6a,g6u);
  g6t := (g6a^4*g6b^4)^2; g6r := (g6a^2*g6b^2)^4;
  g6bases := [];
  for g6i in [8,16,32] do
    Add(g6bases,[g6a^g6i]);
    Add(g6bases,[g6a^g6i,g6c^2]);
    Add(g6bases,[g6a^g6i,g6c^4]);
    Add(g6bases,[g6a^g6i,g6u]);
    Add(g6bases,[g6a^g6i,g6u*g6v]);
    Add(g6bases,[g6a^g6i,g6u*g6v^-1]);
    Add(g6bases,[g6a^g6i,g6u^2,g6v^2]);
    Add(g6bases,[g6a^g6i,g6c^2,g6u*g6v]);
    Add(g6bases,[g6a^g6i,g6u*g6v,g6w]);
    Add(g6bases,[g6a^g6i,g6w^2]);
  od;
  for g6q in [g6t,g6r] do
    Add(g6bases,[g6a^16,g6c^2,g6q]);
    Add(g6bases,[g6a^16,g6c^4,g6q]);
    Add(g6bases,[g6a^8,g6u,g6q]);
    Add(g6bases,[g6a^32,g6c^2,g6q]);
  od;
  # Baseline: the parent's order-128 matrix group (kept so the output is never empty).
  g6R := ZmodnZ(16); g6I := IdentityMat(3,g6R); g6gens := [];
  for g6i in [1..2] do
    g6T := List(g6I,ShallowCopy); g6T[g6i][3] := One(g6R);
    Add(g6gens,g6T);
  od;
  g6T := List(g6I,ShallowCopy); g6T[1][2] := 4*One(g6R);
  Add(g6gens,g6T);
  g6alt := Image(IsomorphismPcGroup(Group(g6gens)));
  g6phi := FrattiniSubgroup(g6alt);
  g6best := g6alt;
  g6bestscore := Maximum(List(EvKernelsToC4(g6alt),g6q -> EvMatch(EvInv(g6q),EvInv(g6phi))))
                 + LogInt(Size(g6alt),2)/100000;
  g6classes := [4,5,6];
  for g6i in [1..Length(g6bases)] do
    g6rels := Concatenation(g6bases[g6i],List(g6bases[g6i],g6s),
      List(g6bases[g6i],g6s2));
    for g6j in g6classes do
      g6P := Image(EpimorphismPGroup(g6F/g6rels,2,g6j));
      if IsPGroup(g6P) and not IsAbelian(g6P) and Size(g6P)>=512 and
         Size(g6P)<=8192 and Length(AbelianInvariants(g6P))<=4 and
         ForAny(AbelianInvariants(g6P),g6ai -> g6ai mod 4=0) then
        g6phi := FrattiniSubgroup(g6P);
        g6m := Maximum(List(EvKernelsToC4(g6P),g6q -> EvMatch(EvInv(g6q),EvInv(g6phi))));
        g6sc := g6m + LogInt(Size(g6P),2)/100000;
        if g6sc > g6bestscore then g6bestscore := g6sc; g6best := g6P; fi;
      fi;
    od;
  od;
  return g6best;
end;
