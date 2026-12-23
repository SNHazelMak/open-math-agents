SetPrintFormattingStatus("*stdout*", false);;
# How to get dim H^1(Q, L0) with stock GAP.
P := SmallGroup(8, 3);
M := First(NormalSubgroups(P), N -> Size(N) = 4 and IsElementaryAbelian(N));
S := Centre(P);
Print("M ", Size(M), " S ", Size(S), "\n");
hom := NaturalHomomorphismByNormalSubgroup(P, M);
Q := Image(hom);
Print("Q ", Size(Q), " ", StructureDescription(Q), "\n");
# meat-axe module for conjugation action of Q on S = L0
pc := Pcgs(S);
pre := q -> PreImagesRepresentative(hom, q);
mats := List(GeneratorsOfGroup(Q), g ->
  List(pc, x -> ExponentsOfPcElement(pc, pre(g) * x * pre(g)^-1) * One(GF(2))));
Print("mats ", mats, "\n");
gm := GModuleByMats(mats, GF(2));
Print("module ", gm, "\n");
Print("cohomology1 ", GroupCohomology(Q, gm, 1), "\n");
QUIT;
