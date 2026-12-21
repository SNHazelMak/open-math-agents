Candidate := function()
  local g5F,g5a,g5b,g5s,g5s2,g5c,g5u,g5v,g5w,g5t,g5r,g5z,
        g5bases,g5classes,g5best,g5bestscore,g5i,g5j,g5rels,g5P,
        g5phi,g5m,g5q,g5ai,g5scorex,        g5R,g5I,g5gens,g5T,g5mat,g5N,g5R2,g5I2,g5alt;
  g5F := FreeGroup("a","b"); g5a := g5F.1; g5b := g5F.2;
  g5s := g5x -> MappedWord(g5x,[g5a,g5b],[g5b,(g5a*g5b)^-1]);
  g5s2 := g5x -> g5s(g5s(g5x));
  g5c := Comm(g5a,g5b); g5u := Comm(g5a,g5c); g5v := Comm(g5b,g5c);
  g5w := Comm(g5a,g5u); g5t := (g5a^4*g5b^4)^2;
  g5r := (g5a^2*g5b^2)^4; g5z := (g5a*g5b)^8;
  g5bases := [];
  for g5i in [8,16] do
    Add(g5bases,[g5a^g5i]);
    Add(g5bases,[g5a^g5i,g5c^2]);
    Add(g5bases,[g5a^g5i,g5c^4]);
    Add(g5bases,[g5a^g5i,g5u]);
    Add(g5bases,[g5a^g5i,g5v]);
    Add(g5bases,[g5a^g5i,g5u^2]);
    Add(g5bases,[g5a^g5i,g5v^2]);
    Add(g5bases,[g5a^g5i,g5u*g5v]);
    Add(g5bases,[g5a^g5i,g5u*g5v^-1]);
    Add(g5bases,[g5a^g5i,g5w]);
    Add(g5bases,[g5a^g5i,g5w^2]);
    Add(g5bases,[g5a^g5i,g5c^2,g5u^2]);
    Add(g5bases,[g5a^g5i,g5c^2,g5v^2]);
    Add(g5bases,[g5a^g5i,g5c^2,g5u*g5v]);
    Add(g5bases,[g5a^g5i,g5c^4,g5u]);
    Add(g5bases,[g5a^g5i,g5c^4,g5v]);
    Add(g5bases,[g5a^g5i,g5u^2,g5v^2]);
    Add(g5bases,[g5a^g5i,g5u*g5v,g5w]);
  od;
  for g5q in [g5t,g5r] do
    Add(g5bases,[g5a^16,g5c^2,g5q]);
    Add(g5bases,[g5a^16,g5c^4,g5q]);
    Add(g5bases,[g5a^8,g5c^2,g5q]);
    Add(g5bases,[g5a^8,g5u,g5q]);
    Add(g5bases,[g5a^4,g5c^2,g5q]);
  od;
  g5R := Integers mod 32; g5I := IdentityMat(3,g5R); g5gens := [];
  for g5i in [1..2] do
    for g5j in [g5i+1..3] do
      g5T := List(g5I,ShallowCopy); g5T[g5i][g5j] := One(g5R);
      Add(g5gens,g5T);
    od;
  od;
  g5mat := Group(g5gens);
  g5T := List(g5I,ShallowCopy); g5T[1][3] := 16*One(g5R);
  g5N := List(g5I,ShallowCopy); g5N[2][3] := 16*One(g5R);
  g5best := Image(IsomorphismPcGroup(g5mat/Subgroup(g5mat,[g5T,g5N])));
  g5R2 := ZmodnZ(16); g5I2 := IdentityMat(3,g5R2); g5gens := [];
  for g5i in [1..2] do
    g5T := List(g5I2,ShallowCopy); g5T[g5i][3] := One(g5R2);
    Add(g5gens,g5T);
  od;
  g5T := List(g5I2,ShallowCopy); g5T[1][2] := 4*One(g5R2);
  Add(g5gens,g5T);
  g5alt := Image(IsomorphismPcGroup(Group(g5gens)));
  g5best := g5alt;
  g5phi := FrattiniSubgroup(g5best);
  g5m := Maximum(List(EvKernelsToC4(g5best),g5q -> EvMatch(EvInv(g5q),EvInv(g5phi))));
  g5bestscore := g5m + LogInt(Size(g5best),2)/100000;
  g5classes := [4,5,6];
  for g5i in [1..Length(g5bases)] do
    g5rels := Concatenation(g5bases[g5i],List(g5bases[g5i],g5s),
      List(g5bases[g5i],g5s2));
    for g5j in g5classes do
      g5P := Image(EpimorphismPGroup(g5F/g5rels,2,g5j));
      if IsPGroup(g5P) and not IsAbelian(g5P) and Size(g5P)>=512 and
         Size(g5P)<=8192 and Length(AbelianInvariants(g5P))<=4 and
         ForAny(AbelianInvariants(g5P),g5ai -> g5ai mod 4=0) then
        g5phi := FrattiniSubgroup(g5P);
        g5m := Maximum(List(EvKernelsToC4(g5P),g5q -> EvMatch(EvInv(g5q),EvInv(g5phi))));
        g5scorex := g5m + LogInt(Size(g5P),2)/100000;
        if g5scorex > g5bestscore then g5bestscore := g5scorex; g5best := g5P; fi;
      fi;
    od;
  od;
  return g5alt;
end;
