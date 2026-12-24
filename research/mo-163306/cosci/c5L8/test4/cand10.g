SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("pk.g");;
Read("../../../lean/L3/yes_leaf_O6/cand_10.g");;
da := O6Mark11();; P := da[1];; M := da[2];; N := da[3];;
G := List(da[4], x -> ClosureGroup(N, x));;
R := Omega(Centre(P),2,1);; W := Omega(Centre(N),2,1);;
Print("|P|=", Size(P), " |R|=", Size(R), " |W|=", Size(W), " R<=W ", IsSubset(W,R), "\n");
Print("B(G_i)=R? ", List(G, g -> Omega(Centre(g),2,1) = R), " W cap Z(G_i)=R? ", List(G, g -> Intersection(W, Centre(g)) = R), "\n");
rb := EBasis(R);; k := Length(rb);;
w := First(AsList(W), y -> not y in R);;
z := List(G, g -> Comm(w, First(GeneratorsOfGroup(g), y -> not y in N)));;
Print("z_i ", z, " plane? ", Size(Subgroup(R, z)), "\n");
pfN := PacketFn(N, R, rb);;
pfG := List(G, g -> PacketFn(g, R, rb));;
pfM := PacketFn(M, R, rb);;
Print("F_N(0)=", pfN.zero, "\n");
for j in [1..Length(pfN.pts)] do
  Print("lambda ", pfN.pts[j][1], " zi-values ", List(z, zz -> zz in KerL(R, rb, pfN.pts[j][1])),
        " F_N ", pfN.pts[j][2], " F_M ", pfM.pts[j][2], " F_G ", List(pfG, f -> f.pts[j][2]),
        " A ", List([1..3], i -> SwitchA(pfG[i].pts[j][2], pfN.pts[j][2])), "\n");
od;
Print("F_G(0) ", List(pfG, f -> f.zero), "\n");
Print("rel packet matches 1-2,1-3,2-3: ", List([[1,2],[1,3],[2,3]], p -> Length(PacketMatches(pfG[p[1]], pfG[p[2]], k, 100))), "\n");
Print("intrinsic packet equiv kernels M,N: ", PacketEquiv(M, N), "\n");
QUIT;
