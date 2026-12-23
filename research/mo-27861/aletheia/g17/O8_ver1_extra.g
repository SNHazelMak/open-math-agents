Read("O8_core.g");;
for id in [300,370] do
  g:=SmallGroup(729,id);
  if AbelianInvariants(g)<>[3,3,3] or AbelianInvariants(Centre(g))<>[3,3] then
    Error("wrong source types");
  fi;
  Print("TYPES ",IdGroup(g)," W=",AbelianInvariants(g)," centre=",AbelianInvariants(Centre(g)),"\n");
od;
O8Search(3,8,6,[300,370],true);
O8Search(3,8,7,[4378],true);
Print("O8 residual controls complete\n");
QUIT_GAP(0);
