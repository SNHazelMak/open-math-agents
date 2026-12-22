Print("X ro ", IsReadOnlyGlobal("X"), "\n");
Print("D ro ", IsReadOnlyGlobal("D"), "\n");
LoadPackage("smallgrp");
Print("after X ro ", IsReadOnlyGlobal("X"), "\n");
YY := DirectProduct(DihedralGroup(8), CyclicGroup(2));
Print("size ", Size(YY), "\n");
QUIT;
