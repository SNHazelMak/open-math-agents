Read("derived_check.g");; for id in [1..NumberSmallGroups(64)] do CheckP2(SmallGroup(64,id),64,id); od; for d in Detail do Print(d,"\n"); od; QUIT;
