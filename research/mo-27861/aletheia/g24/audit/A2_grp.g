Read("../../screenlib.g");;
ScreenSelfTest();
SetPrintFormattingStatus("*stdout*",false);;
for id in [[8,3],[256,328]] do
  P:=SmallGroup(id[1],id[2]);
  Ms:=Filtered(NormalSubgroups(P),N->IsElementaryAbelian(N) and Size(N)=2^5);
  if id[1]=8 then Ms:=Filtered(NormalSubgroups(P),N->IsElementaryAbelian(N) and Size(N)=4); fi;
  r:=RankPGroup(Omega(Centre(P),2,1));
  Print(id," r=",r," normal maxima ",Length(Ms)," [|C|/|M|] ",List(Ms,M->Size(Centralizer(P,M))/Size(M)),"\n");
  if Length(Ms)>1 and (r>=2 or ForAny(Ms,M->Centralizer(P,M)<>M)) then ScreenFail("uniqueness"); fi;
od;
ScreenPass();
