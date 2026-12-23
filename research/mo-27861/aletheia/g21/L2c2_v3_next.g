Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
ScreenSelfTest();;
# Verifier V3: second successor for two E=2^(D-2) cases at order 4096, built independently.
Build := function(D,k,B,delta)
  local F, g, x, y, z, rels, i, j, G, epi;
  F := FreeGroup(k+2);
  g := GeneratorsOfGroup(F); x := g[1]; y := g{[2..k+1]}; z := g[k+2];
  rels := [x^(2^D)/z, z^2, Comm(z,x), y[1]^2];
  for i in [1..k] do
    Add(rels, Comm(z,y[i]));
    for j in [i+1..k] do Add(rels, Comm(y[i],y[j])/z^B[i][j]); od;
    if i<k then Add(rels, y[i]^x/(y[i]*y[i+1])); else Add(rels, y[i]^x/(y[i]*z^delta)); fi;
  od;
  G := F/rels;
  epi := EpimorphismPGroup(G,2,D+4);
  return Image(epi);
end;;
for c in [[7,4,1],[6,5,1]] do
  D:=c[1]; k:=c[2]; B:=NullMat(k,k);
  P := Build(D,k,B,c[3]);
  A := AutSucc(P);
  A2 := AutSucc(A);
  Print("CASE ",c," |P|=",Size(P)," |A|=",Size(A)," |AutA|=",Size(A2),
    " expZ: ",[Exponent(Centre(P)),Exponent(Centre(A)),Exponent(Centre(A2))],
    " 2grp: ",IsPGroup(A2),"\n");
od;
QUIT_GAP(0);
