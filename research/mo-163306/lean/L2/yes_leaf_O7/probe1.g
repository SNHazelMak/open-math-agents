# O7 shape probe: sigma-closed class-2/3 presentation.
# Centre target: r=d=s=1, common line-action on the extra involution w.
SizeScreen([4000, 24]);
F := FreeGroup("x","y","t","a","b","c","u","w","z0","z1","z2","p");
x:=F.1; y:=F.2; t:=F.3; a:=F.4; b:=F.5; c:=F.6;
u:=F.7; w:=F.8; z0:=F.9; z1:=F.10; z2:=F.11; p:=F.12;
cent := [z0, z1, z2, p];
gens := [x,y,t,a,b,c,u,w,z0,z1,z2,p];
r := [x^2, y^2, t^4/z0, a^8, b^8, c^8, a^4/z0, b^4/z0, c^4/z0,
      u^2, w^2, z0^2, z1^2, z2^2, p^2, Comm(x,y)];
for z in cent do
  for g in gens do
    Add(r, Comm(z, g));
  od;
od;
Append(r, [Comm(w,t), Comm(w,a), Comm(w,b), Comm(w,c), Comm(w,u),
           Comm(w,x)/z1, Comm(w,y)/z2,
           Comm(u,x), Comm(u,y), Comm(u,a), Comm(u,b), Comm(u,c), Comm(u,w),
           Comm(u,t)/z0,
           Comm(a,b)/u, Comm(b,c)/u, Comm(c,a)/u,
           Comm(a,x)/p, Comm(a,y)/p,
           Comm(b,x), Comm(b,y)/p,
           Comm(c,x)/p, Comm(c,y),
           Comm(a,t)/z1, Comm(b,t)/z2, Comm(c,t)/(z1*z2),
           Comm(t,x), Comm(t,y)]);
q := EpimorphismPGroup(F/r, 2, 5);
P := Image(q);
Print("size ", Size(P), " class ", NilpotencyClassOfGroup(P),
      " d ", RankPGroup(P), " ab ", AbelianInvariants(P),
      " exp ", Exponent(P), "\n");
imgs := List(gens, g -> Image(q, g));
xx:=imgs[1]; yy:=imgs[2]; tt:=imgs[3]; aa:=imgs[4]; bb:=imgs[5]; cc:=imgs[6];
uu:=imgs[7]; ww:=imgs[8]; zz0:=imgs[9]; zz1:=imgs[10]; zz2:=imgs[11]; pp:=imgs[12];
D := Subgroup(P, [aa,bb,cc,uu,ww,zz0,zz1,zz2,pp]);
N := ClosureGroup(D, tt);
M := ClosureGroup(D, [xx, yy]);
Print("orders P/D/N/M ", Size(P), " ", Size(D), " ", Size(N), " ", Size(M), "\n");
Print("P/M ", AbelianInvariants(P/M), " P/N ", AbelianInvariants(P/N), "\n");
Print("MN=P ", ClosureGroup(M, N) = P, " D=McapN ", Intersection(M, N) = D, "\n");
Om := function(G)
  return Subgroup(G, Filtered(GeneratorsOfGroup(Centre(G)), z -> Order(z) = 2));
end;
# Omega1 of the centre, as a subgroup of P
Om1 := function(H)
  local Z, gensZ;
  Z := Centre(H);
  gensZ := Filtered(MinimalGeneratingSet(Z), z -> Order(z) = 2);
  if gensZ = [] then return Subgroup(P, []); fi;
  return Subgroup(P, gensZ);
end;
RR := Om1(P); WW := Om1(N); UU := Om1(M); SS := Om1(D);
Print("|R| ", Size(RR), " |W| ", Size(WW), " |U| ", Size(UU), " |S| ", Size(SS), "\n");
Print("W<=D ", IsSubset(D, WW), " orders of lifts ", Order(xx), " ", Order(yy), " ", Order(tt), " ", Order(aa), "\n");
Print("|N'| ", Size(DerivedSubgroup(N)), " |M'| ", Size(DerivedSubgroup(M)),
      " |P'| ", Size(DerivedSubgroup(P)), "\n");
Print("N ab ", AbelianInvariants(N), " M ab ", AbelianInvariants(M), "\n");
Print("class N/M ", NilpotencyClassOfGroup(N), " ", NilpotencyClassOfGroup(M), "\n");
Gs := List([xx, yy, xx*yy], h -> ClosureGroup(N, h));
Print("G sizes ", List(Gs, Size), "\n");
Print("G ab ", List(Gs, AbelianInvariants), "\n");
Print("G' ", List(Gs, G -> Size(DerivedSubgroup(G))), "\n");
Print("G Z ", List(Gs, G -> Size(Centre(G))), "\n");
# faithful action of P/N on N/N'
NN := DerivedSubgroup(N);
phi := NaturalHomomorphismByNormalSubgroup(N, NN);
act := function(h)
  return GroupHomomorphismByImagesNC(Image(phi), Image(phi),
    GeneratorsOfGroup(Image(phi)),
    List(GeneratorsOfGroup(Image(phi)), g -> Image(phi, PreImagesRepresentative(phi, g)^h)));
end;
ax := act(xx); ay := act(yy);
Print("action orders ", Order(ax), " ", Order(ay), " ", Order(ax*ay), " faithful ",
      Size(Group(ax, ay)) = 4, "\n");
QUIT;
