Print(Filtered(NamesGVars(), x -> IsMatchingSublist(LowercaseString(x), "rankpgroup")
  or IsMatchingSublist(LowercaseString(x), "prank")), "\n");
QUIT_GAP(0);
