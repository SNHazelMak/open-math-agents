src:=StringFile("P8_check_lift.g");;
Read(InputTextString(src{[1..PositionSublist(src,"P8Ab:=")-1]}));
row:=fail;;
for ix in [1..Length(P8Rows)] do
  row:=P8Rows[ix];
  ys:=Filtered(row[8],i->P8Filter(P8JProfiles[i],row));
  if ys<>[] then Print("NEW ",[ix,row[1],row[2],row[3],row[6],row[7],ys],"\n"); fi;
od;
Print("FILTER COMPLETE ",Length(P8Rows),"\n");
QUIT;
