SizeScreen([4000, 24]);
LoadPackage("polycyclic");
F := FreeGroup("a","b","c");
col := SingleCollector(F, [2,2,2]);
SetCommutator(col, 2, 1, F.3);
G := PcpGroupByCollectorNC(col);
Print("NC ", G, "\n");
if G <> fail then
  Print("size ", Size(G), " class ", NilpotencyClassOfGroup(G), "\n");
fi;
col2 := SingleCollector(F, [2,2,2]);
SetConjugate(col2, 2, 1, F.2*F.3);
H := PcpGroupByCollectorNC(col2);
Print("conj ", H, "\n");
if H <> fail then Print("sizeH ", Size(H), "\n"); fi;
QUIT;
