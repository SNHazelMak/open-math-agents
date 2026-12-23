finish:=StringFile("Ltc2_check_finish.g");;
Read(InputTextString(finish{[1..PositionSublist(finish,"LtcFinish(\"")-1]}));
for source in ["Ltc2_check_cyclow.out","Ltc2_check_cyca.out","Ltc2_check_cycb.out","Ltc2_check_cycc.out"] do
  LtcFinish(source,3,1,56092);
od;
Print("EXT COMPLETE\n");
QUIT;
