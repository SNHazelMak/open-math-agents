LoadPackage("autpgrp");;
PofN := function(N)
  local F,a,b,z,rels,G,iso;
  F:=FreeGroup("a","b","z");; a:=F.1; b:=F.2; z:=F.3;
  rels:=[a^(2*N), b^2, z^N, Comm(a,z), Comm(b,z),
         z^2*a^(-N-4), b*a*b*a*z^(-N/2-1)];
  G:=F/rels;
  iso:=IsomorphismPcGroup(G);
  if iso=fail then return fail; fi;
  return Image(iso);
end;;
for e in [2..10] do
  N:=2^e; P:=PofN(N);
  Print("N ",N," P ",Size(P)," CL ",NilpotencyClassOfGroup(P),
        " Z ",AbelianInvariants(Centre(P))," AB ",AbelianInvariants(P/DerivedSubgroup(P)),
        " ISO512 ",e=6 and IsomorphismGroups(P,SmallGroup(512,2014))<>fail,"\n");
  A:=AutomorphismGroupPGroup(P);
  Print("AUT ",A.size," EQUAL ",A.size=Size(P),"\n");
od;
QUIT_GAP(0);;
