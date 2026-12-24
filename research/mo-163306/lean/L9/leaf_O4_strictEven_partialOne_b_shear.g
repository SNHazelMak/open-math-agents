# L9 partialOne_b: screen of Lemma S (alpha1 shear lemma).
# x acts on I = GF(2)^k; V = <w,c> with x: w->w, c->c+w.
# delta in Hom_x(V,I) is (z,y) with x z = z, x y = y + z.  For injective delta_2, delta_3
# with z_2 <> z_3 (both nonzero) and the image planes P_2, P_3, claim P_2 meet P_3 = 0.
SizeScreen([4000,24]);
tested := 0; bad := 0;
for k in [3..5] do
  V := GF(2)^k;
  vecs := Filtered(Elements(V), v -> not IsZero(v));
  for trial in [1..60] do
    x := RandomInvertibleMat(k, GF(2));
    fixed := Filtered(vecs, z -> z*x = z);
    homs := [];
    for z in fixed do
      for y in Elements(V) do
        if y*x = y + z and RankMat([z,y]) = 2 then Add(homs, [z,y]); fi;
      od;
    od;
    for h2 in homs do for h3 in homs do
      if h2[1] <> h3[1] then
        tested := tested + 1;
        P2 := Subspace(V, h2); P3 := Subspace(V, h3);
        if Dimension(Intersection(P2,P3)) <> 0 then bad := bad + 1; fi;
      fi;
    od; od;
  od;
od;
Print("shear lemma: pairs tested ", tested, " failures ", bad, "\n");
QUIT;
