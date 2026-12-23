for n in ["RankPGroup","PRank","PGroupRank","AbelianRank","Rank",
 "ElementaryAbelianRank","IsElementaryAbelian","DirectFactorsOfGroup",
 "ConjugacyClassesSubgroups","LatticeSubgroups"] do
 Print(n, " ", IsBoundGlobal(n), "\n");
od;
for G in [SmallGroup(8,3), SmallGroup(8,4), SmallGroup(4,2),
 CyclicGroup(8), DirectProduct(SmallGroup(8,3),CyclicGroup(2))] do
 Print(IdGroup(G)," order ",Size(G)," RankPGroup=",RankPGroup(G),
 " AbelianRank=",AbelianRank(G),"\n");
 Print(" factors ", List(DirectFactorsOfGroup(G), H -> [IdGroup(H),IsAbelian(H),Size(H)]), "\n");
od;
QUIT;
