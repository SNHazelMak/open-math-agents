# Independent verifier checks for S1. Not a copy of S1_screen.g.
SizeScreen([240, 100]);;

# 1. Derived-subgroup bounds used for the order-8 central quotients,
#    through order 256 (the proof claims all orders; 512 is too large).
bad := [];
q8 := [];
cyc := [];
for n in [8, 16, 32, 64, 128, 256] do
  for i in [1..NrSmallGroups(n)] do
    I := SmallGroup(n, i);
    if IsAbelian(I) then continue; fi;
    cen := Centre(I);
    j := n / Size(cen);
    if j > 8 then continue; fi;
    Q := I/cen;
    id := IdGroup(Q);
    if IsCyclic(Q) then Add(cyc, [n, i, id]); fi;
    if id = [8, 4] then Add(q8, [n, i]); fi;
    e := Exponent(Q);
    dsz := Size(DerivedSubgroup(I));
    if j = 4 and (e <> 2 or dsz <> 2) then Add(bad, ["index4", n, i, e, dsz]); fi;
    if j = 8 and id = [8, 5] and (e <> 2 or dsz > 8) then
      Add(bad, ["c23", n, i, e, dsz]);
    fi;
    if j = 8 and id = [8, 2] and dsz > 2 then Add(bad, ["c4c2", n, i, dsz]); fi;
    if j = 8 and id = [8, 3] and dsz > 4 then Add(bad, ["d8", n, i, dsz]); fi;
    if Maximum(AbelianInvariants(I)) > e * Exponent(cen) then
      Add(bad, ["exp", n, i]);
    fi;
  od;
od;
Print("DERIVED bad=", Length(bad), " q8=", Length(q8), " cyclic_quotients=", Length(cyc), "\n");
if Length(bad) > 0 then Print(bad[1], "\n"); fi;

# 2. Controls named in the screen, recomputed directly.
d8 := SmallGroup(8, 3);
Print("D8_fixed ", IdGroup(Image(IsomorphismPcGroup(AutomorphismGroup(d8)))) = [8, 3], "\n");
g := SmallGroup(64, 31);
B := Image(IsomorphismPcGroup(AutomorphismGroup(g)));
Print("C4_control ", IdGroup(B), " ", Size(AutomorphismGroup(B)), "\n");
s3 := SmallGroup(6, 1);
Print("S3_complete ", Size(Centre(s3)) = 1 and Size(AutomorphismGroup(s3)) = 6, "\n");

# 3. Direct-product shear factor for a few nonabelian H, matching O2 (1) at C2.
#    |Aut(H x C2)| should be divisible by 8|Aut H| is not claimed; the lower
#    bound is |Aut H| * |Hom(H,C2)| * |Hom(C2,Z(H))|.
shear_bad := [];
for pair in [[8, 3], [8, 4], [16, 3], [16, 4], [32, 6]] do
  H := SmallGroup(pair[1], pair[2]);
  X := DirectProduct(H, CyclicGroup(2));
  lo := Size(AutomorphismGroup(H)) * Size(Hom(H, CyclicGroup(2)))
        * Size(Hom(CyclicGroup(2), Centre(H)));
  if Size(AutomorphismGroup(X)) < lo then Add(shear_bad, pair); fi;
od;
Print("SHEAR bad=", shear_bad, "\n");

# 4. No noncyclic odd p-group through the listed orders has p-group Aut.
odd_bad := [];
for n in [9, 27, 81, 25, 49, 121, 169] do
  p := Factors(n)[1];
  for i in [1..NrSmallGroups(n)] do
    g := SmallGroup(n, i);
    if IsCyclic(g) then continue; fi;
    A := AutomorphismGroup(g);
    if Size(A) = p ^ PValuation(Size(A), p) then Add(odd_bad, [n, i]); fi;
  od;
od;
Print("ODD bad=", odd_bad, "\n");
Print("VER1 CHECK DONE\n");
QUIT;
