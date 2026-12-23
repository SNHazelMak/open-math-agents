# Modular group of order 256: a^128=1, b^2=1, a^b = a^65.
# Has a C4 quotient. Search two commuting involutory autos preserving a C4-kernel.
SizeScreen([2000, 12]);;
LoadPackage("autpgrp");;
g := GeneratorsOfGroup(FreeGroup(8));
# pc: g1=b, g2=a, g3=a^2, g4=a^4, g5=a^8, g6=a^16, g7=a^32, g8=a^64. relative order 2.
c := SingleCollector(g, 2);
SetPower(c, 2, g[3]); SetPower(c, 3, g[4]); SetPower(c, 4, g[5]);
SetPower(c, 5, g[6]); SetPower(c, 6, g[7]); SetPower(c, 7, g[8]);
# a^b = a * a^64 = g2 * g8
SetConjugate(c, 2, 1, g[2] * g[8]);
# higher powers of a are conjugated accordingly: (a^{2^k})^b = (a^b)^{2^k}
SetConjugate(c, 3, 1, g[3] * g[8]); # may be wrong; check confluence
if not IsConfluent(c) then
  Print("mod presentation not confluent, trying identity action on squares\n");
  c := SingleCollector(g, 2);
  SetPower(c, 2, g[3]); SetPower(c, 3, g[4]); SetPower(c, 4, g[5]);
  SetPower(c, 5, g[6]); SetPower(c, 6, g[7]); SetPower(c, 7, g[8]);
  SetConjugate(c, 2, 1, g[2] * g[8]);
fi;
Print("confluent ", IsConfluent(c), "\n");
if not IsConfluent(c) then QUIT; fi;
N := GroupByRws(c);
Print("|N|=", Size(N), " ab ", AbelianInvariants(N), " cl ", NilpotencyClassOfGroup(N), "\n");
A := AutomorphismGroupPGroup(N);
Print("|Aut|=", A.size, "\n");
QUIT;
