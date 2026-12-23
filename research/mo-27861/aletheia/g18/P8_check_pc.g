# Use the pcp Schur-cover method, turning the resulting cover back into
# a finite pc group inside P5Cover, just as for its usual fp-group method.
P8PC:=StringFile("../g16/P5_check.g");;
P8PC:=P8PC{[PositionSublist(P8PC,"P5Cover :=")..PositionSublist(P8PC,"P5Orbits:=")-1]};;
P8PC:=ReplacedString(P8PC,"local ep,C","local pcmap,ep,C");;
P8PC:=ReplacedString(P8PC,"ep:=EpimorphismSchurCover(I);",
 "pcmap:=IsomorphismPcpGroup(I); ep:=EpimorphismSchurCover(Image(pcmap))*InverseGeneralMapping(pcmap);");;
P8PC:=ReplacedString(P8PC,"AbelianInvariantsMultiplier(I)","AbelianInvariantsMultiplier(Image(pcmap))");;
Read(InputTextString(P8PC));
