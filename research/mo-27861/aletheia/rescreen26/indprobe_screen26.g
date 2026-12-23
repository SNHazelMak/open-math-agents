Print("RankPGroup ", IsBound(RankPGroup), "\n");
Print("Elementary ", IsBound(IsElementaryAbelian), "\n");
Print("Rank ", IsBound(Rank), "\n");
for G in [SmallGroup(8,4), SmallGroup(8,3), ElementaryAbelianGroup(8)] do
  Print(IdGroup(G), " rankp=", RankPGroup(G), "\n");
od;
QUIT_GAP(0);
