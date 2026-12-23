Print(HELP_VIEWER, "\n");
s := String(Documentation("CodePcGroup"));
Print(s{[1..Minimum(1500, Length(s))]}, "\n");
QUIT;
