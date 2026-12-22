SizeScreen([200, 200]);;
Print("GAP ", GAPInfo.Version, " abelian check\n");
Print("phi512 ", Phi(512), " autC512 ", AbelianInvariants(AutomorphismGroup(CyclicGroup(512))), "\n");
A := AbelianGroup([2, 128]);
AA := Image(IsomorphismPcGroup(AutomorphismGroup(A)));
Print("C2xC128 |Aut| ", Size(AA), " inv ", AbelianInvariants(AA), "\n");
Print("C2xC128 aut-not-self ", IsomorphismGroups(AA, A) = fail, "\n");
Print("C2xC128 aut-not-C512 ", IsomorphismGroups(AA, CyclicGroup(512)) = fail, "\n");
B := AbelianGroup([4, 16]);
P := Image(IsomorphismPcGroup(AutomorphismGroup(B)));
Print("C4xC16 |Aut| ", Size(P), " inv ", AbelianInvariants(P), "\n");
AP := AutomorphismGroup(P);
Print("C4xC16 |AutAut| ", Size(AP), " iso-to-C4xC16 ",
      IsomorphismGroups(Image(IsomorphismPcGroup(AP)), B) <> fail, "\n");
hits := [];
nmatch := 0;
for a in [1..9] do
  for G in AllSmallGroups(2^a, IsAbelian) do
    s := Size(AutomorphismGroup(G));
    nmatch := nmatch + 1;
    if s = 256 then
      Add(hits, [2^a, IdSmallGroup(G), AbelianInvariants(G)]);
    fi;
  od;
od;
Print("abelian groups order<=512 checked ", nmatch, "\n");
Print("hits ", hits, "\n");
Print("ABELIAN DONE\n");
QUIT;
