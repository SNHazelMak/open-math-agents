# Nonsplit class-3 presentation avoiding three-subgroup collapses.
# w=[a,b] in D, moved by the lines; [a,x,a] and [c,t,c] give class 3 in M and N.
SizeScreen([8000, 24]);

TryPres := function(tag, extra)
  local F, t, x, y, a, b, c, z1, z2, z3, z4, r, g, G, hom, P, imgs, alive;
  F := FreeGroup("t","x","y","a","b","c","z1","z2","z3","z4");
  t:=F.1; x:=F.2; y:=F.3; a:=F.4; b:=F.5; c:=F.6;
  z1:=F.7; z2:=F.8; z3:=F.9; z4:=F.10;
  r := [t^4, y^2, a^2, b^2, c^2, x^4, z1^2, z2^2, z3^2, z4^2,
        x^2 / Comm(a,t),
        Comm(a,b)*Comm(b,a), # placeholder overwritten below
        Comm(x,y), Comm(t,x), Comm(t,y),
        Comm(a,y), Comm(b,x), Comm(b,y), Comm(a,c), Comm(b,c),
        Comm(c,x), Comm(c,y),
        Comm(a,b)/z1 * z1, # will set w=[a,b] by not forcing [a,b]=1
        ];
  # rebuild cleanly
  r := [t^4, y^2, a^2, b^2, c^2, x^4,
        z1^2, z2^2, z3^2, z4^2,
        x^2 / Comm(a,t),
        Comm(x,y), Comm(t,x), Comm(t,y),
        Comm(c,x), Comm(c,y),
        Comm(Comm(a,b), x)/z1,
        Comm(Comm(a,b), y)/z2,
        Comm(Comm(a,b), t),
        Comm(Comm(a,x), a)/z3,
        Comm(Comm(c,t), c)/z4];
  for g in GeneratorsOfGroup(F) do
    Add(r, Comm(z1, g)); Add(r, Comm(z2, g));
    Add(r, Comm(z3, g)); Add(r, Comm(z4, g));
  od;
  Append(r, extra);
  G := F/r;
  hom := EpimorphismPGroup(G, 2, 4);
  P := Image(hom);
  imgs := List(GeneratorsOfGroup(G), gg -> Image(hom, gg));
  alive := List(imgs{[7,8,9,10]}, Order);
  Print(tag, " |P|=", Size(P), " class=", NilpotencyClassOfGroup(P),
        " d=", RankPGroup(P), " ab=", AbelianInvariants(P),
        " exp=", Exponent(P), " z-orders ", alive,
        " x2=at ", imgs[2]^2 = Comm(imgs[4], imgs[1]),
        " [ab,x] ", Order(Comm(Comm(imgs[4], imgs[5]), imgs[2])),
        " [ax,a] ", Order(Comm(Comm(imgs[4], imgs[2]), imgs[4])),
        " [ct,c] ", Order(Comm(Comm(imgs[6], imgs[1]), imgs[6])), "\n");
  return P;
end;

TryPres("A", []);
QUIT;
