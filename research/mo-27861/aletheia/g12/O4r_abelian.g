SizeScreen([200, 200]);;
Print("GAP ", GAPInfo.Version, " abelian check\n");
# (Z/2^aZ)* for a>=3 is C_2 x C_{2^{a-2}}.
Print("phi512 ", Phi(512), " autC512 ", AbelianInvariants(AutomorphismGroup(CyclicGroup(512))), "\n");
A := AbelianGroup([2, 128]);
AA := AutomorphismGroup(A);
Print("C2xC128 |Aut| ", Size(AA), " inv ", AbelianInvariants(Image(IsomorphismPcGroup(AA))), "\n");
B := AbelianGroup([4, 16]);
BB := AutomorphismGroup(B);
P := Image(IsomorphismPcGroup(BB));
Print("C4xC16 |Aut| ", Size(P), " inv ", AbelianInvariants(P), "\n");
AP := AutomorphismGroup(P);
Print("C4xC16 |AutAut| ", Size(AP), " iso ", IsomorphismGroups(Image(IsomorphismPcGroup(AP)), B) <> fail, "\n");
# Every abelian 2-group of order <= 2^12, compare |Aut| with the 2-power criterion.
nmatch := 0;;
for a in [1..12] do
  for G in AllSmallGroups(2^a, IsAbelian) do
    s := Size(AutomorphismGroup(G));
    nmatch := nmatch + 1;
    if s = 256 then
      Print("HIT order ", 2^a, " id ", IdSmallGroup(G), " inv ", AbelianInvariants(G), "\n");
    fi;
  od;
od;
Print("abelian groups checked ", nmatch, "\n");
Print("ABELIAN DONE\n");
QUIT;
