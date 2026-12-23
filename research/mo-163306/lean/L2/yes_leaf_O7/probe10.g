# Screen library groups and one nonsplit presentation for equal M/N torsion.
SizeScreen([8000, 24]);
LoadPackage("smallgrp");

Cheap := function(G)
  return [Size(G), AbelianInvariants(G), Size(Centre(G)),
          Size(DerivedSubgroup(G)), AbelianInvariants(DerivedSubgroup(G)),
          NilpotencyClassOfGroup(G), Exponent(G),
          Length(AbelianInvariants(G))];
end;

# One C2^2-kernel and one C4-kernel, cheap invariants only.
Screen := function(name, P)
  local ab, phi, V, pc, d, funcs, f, kerbasis, K, N, hab, A, gens, ords, C4, c, t, hom, M, best;
  if not IsPGroup(P) or PrimePGroup(P) <> 2 then
    Print(name, " not 2-group\n"); return;
  fi;
  if not IsPcGroup(P) then P := Image(IsomorphismPcGroup(P)); fi;
  ab := AbelianInvariants(P);
  Print(name, " |P|=", Size(P), " class=", NilpotencyClassOfGroup(P),
        " d=", Length(ab), " ab=", ab, " exp=", Exponent(P),
        " |P'|=", Size(DerivedSubgroup(P)), "\n");
  if Length(ab) < 3 or Length(ab) > 5 or Size(P) < 512 or Size(P) > 16384 then
    Print("  skip range\n"); return;
  fi;
  phi := NaturalHomomorphismByNormalSubgroup(P, FrattiniSubgroup(P));
  V := Image(phi); pc := Pcgs(V); d := Length(pc);
  funcs := Filtered(Tuples([0, 1] * Z(2), d), v -> not IsZero(v));
  # print up to 4 distinct N abelianizations among index-4 C2^2 kernels
  best := [];
  for f in funcs{[1..Minimum(6, Length(funcs))]} do
    # skip; full pair search below is enough if d is small
  od;
  hab := NaturalHomomorphismByNormalSubgroup(P, DerivedSubgroup(P));
  A := Image(hab);
  gens := IndependentGeneratorsOfAbelianGroup(A);
  ords := List(gens, Order);
  C4 := CyclicGroup(IsPcGroup, 4); c := MinimalGeneratingSet(C4)[1];
  Ms := [];
  for t in Cartesian(List(ords, function(o)
      if o mod 4 = 0 then return [0, 1, 2, 3]; else return [0, 2]; fi; end)) do
    if Length(Ms) >= 8 then break; fi;
    if ForAny(t, x -> x mod 2 = 1) then
      hom := GroupHomomorphismByImagesNC(A, C4, gens, List(t, x -> c^x));
      if Size(Image(hom)) = 4 then
        Add(Ms, PreImage(hab, Kernel(hom)));
      fi;
    fi;
  od;
  M := fail;
  # first C2^2 kernel with MN=P and nonabelian
  N := fail;
  for i1 in [1..Length(funcs)] do
    for i2 in [i1+1..Length(funcs)] do
      if Position(funcs, funcs[i1]+funcs[i2]) > i2 then
        kerbasis := NullspaceMat(TransposedMat([funcs[i1]]));
        K := Subgroup(V, List(kerbasis, v -> Product([1..d], s -> pc[s]^IntFFE(v[s]))));
        N := Intersection(PreImage(phi, K),
          PreImage(phi, Subgroup(V, List(NullspaceMat(TransposedMat([funcs[i2]])),
            v -> Product([1..d], s -> pc[s]^IntFFE(v[s]))))));
        if not IsAbelian(N) and Size(DerivedSubgroup(N)) >= 16
           and NilpotencyClassOfGroup(N) >= 3
           and Length(AbelianInvariants(N)) >= 4 then
          for M in Ms do
            if Size(ClosureGroup(M, N)) = Size(P) then
              Print("  HIT N ", Cheap(N), "\n  M ", Cheap(M), "\n");
              return;
            fi;
          od;
        fi;
      fi;
    od;
  od;
  Print("  no cheap-admissible pair in the scanned kernels; sample N ab ");
  if N <> fail then Print(AbelianInvariants(N), " dN=", Length(AbelianInvariants(N)),
                          " |N'|=", Size(DerivedSubgroup(N))); fi;
  Print("\n");
end;

# --- library constructions ---
H := ElementaryAbelianGroup(4);
reg := Action(H, AsList(H), OnRight);
Print("reg degree ", NrMovedPoints(reg), "\n");
Screen("D8wrC2^2", WreathProduct(DihedralGroup(8), reg));
Screen("Q8wrC2^2", WreathProduct(QuaternionGroup(8), reg));
Screen("C8wrC2^2", WreathProduct(CyclicGroup(8), reg));
Screen("C4wrC2^2", WreathProduct(CyclicGroup(4), reg));

# a few class-3 groups of order 64, wreath with C2
k := 0;
for id in [1..267] do
  if k >= 6 then break; fi;
  G := SmallGroup(64, id);
  if NilpotencyClassOfGroup(G) < 3 then continue; fi;
  if Exponent(G) < 8 then continue; fi;
  k := k + 1;
  Screen(Concatenation("SG64_", String(id), "wrC2"), WreathProduct(G, Group((1,2))));
od;

# --- Borel of GL(4,Z/4) / centre ---
R := Integers mod 4;
n := 4;
ugens := [];
for i in [1..n-1] do
  for j in [i+1..n] do
    m := IdentityMat(n, R); m[i][j] := One(R); Add(ugens, m);
  od;
od;
# all diagonal sign patterns
for mask in [0..15] do
  m := IdentityMat(n, R);
  for i in [1..n] do
    if mask mod 2 = 1 then m[i][i] := One(R)*3; fi;
    mask := QuoInt(mask, 2);
  od;
  Add(ugens, m);
od;
B := Group(ugens);
Print("|Borel| ", Size(B), " class ", NilpotencyClassOfGroup(B),
      " ab ", AbelianInvariants(B), "\n");
# centre of the UT copy: matrices with only (1,4) entry free — take the generator
zmat := IdentityMat(n, R); zmat[1][n] := One(R);
Z := Subgroup(B, [zmat, zmat^2]);
Print("|Zsub| ", Size(Z), "\n");
for name in ["B/Z2", "B/Z4"] do
  if name = "B/Z2" then Q := B / Subgroup(B, [zmat^2]);
  else Q := B / Subgroup(B, [zmat]); fi;
  Print(name, " ", Size(Q), "\n");
  if Size(Q) <= 16384 and Size(Q) >= 512 then Screen(name, Q); fi;
od;

# --- nonsplit presentation ---
F := FreeGroup("t","x","y","a","b","w","z1","z2");
t:=F.1; x:=F.2; y:=F.3; a:=F.4; b:=F.5; w:=F.6; z1:=F.7; z2:=F.8;
cent := [z1, z2];
r := [t^4, y^2, a^2, b^2, w^2, z1^2, z2^2,
      x^2 / Comm(a,t),
      Comm(x,y), Comm(t,x), Comm(t,y), Comm(a,b),
      Comm(a,y), Comm(b,x), Comm(b,y),
      Comm(w,t), Comm(w,a), Comm(w,b),
      Comm(w,x)/z1, Comm(w,y)/z2,
      Comm(Comm(a,x), y)/z1,
      Comm(Comm(b,t), a)/z2];
for z in cent do
  for g in GeneratorsOfGroup(F) do Add(r, Comm(z, g)); od;
od;
G := F/r;
Print("nonsplit fp, computing p-quotient class 5\n");
hom := EpimorphismPGroup(G, 2, 5);
P := Image(hom);
Print("nonsplit |P|=", Size(P), " class=", NilpotencyClassOfGroup(P),
      " d=", RankPGroup(P), " ab=", AbelianInvariants(P),
      " exp=", Exponent(P), "\n");
imgs := List(GeneratorsOfGroup(G), g -> Image(hom, g));
Print("orders t x y a b w z1 z2 ", List(imgs, Order), "\n");
Print("x^2 ", Order(imgs[2]^2), " [a,t] ", Order(Comm(imgs[4], imgs[1])),
      " equal ", imgs[2]^2 = Comm(imgs[4], imgs[1]), "\n");
Print("[w,x] ", Order(Comm(imgs[6], imgs[2])), " [w,y] ", Order(Comm(imgs[6], imgs[3])),
      " [[a,x],y] ", Order(Comm(Comm(imgs[4], imgs[2]), imgs[3])), "\n");
if Size(P) >= 512 and Size(P) <= 16384 then Screen("nonsplit", P); fi;
QUIT;
