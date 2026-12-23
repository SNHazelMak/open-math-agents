SetPrintFormattingStatus("*stdout*", false);;
P := SmallGroup(8, 3);
M := First(NormalSubgroups(P), N -> Size(N) = 4 and IsElementaryAbelian(N));
z := OneCocycles(P, M);
Print("keys ", RecNames(z), "\n");
Print("Z1 ", Size(z.oneCocycles), " B1 ", Size(z.oneCoboundaries), "\n");
# try module form
L0 := Centre(P);
z2 := OneCocycles(P, L0);
Print("Z1 centre ", Size(z2.oneCocycles), " B1 ", Size(z2.oneCoboundaries), "\n");
Print("API OK\n");
QUIT;
