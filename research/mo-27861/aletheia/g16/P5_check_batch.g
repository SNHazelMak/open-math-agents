Read("P5_check.g");
if not IsBound(P5Range) then P5Range:=[1..Length(P5Pairs)]; fi;
for index in P5Range do P5Run(index); od;
Print("P5 COMPLETE ",P5Range,"\n");
QUIT;
