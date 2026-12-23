# O7 probe 3: d<=5, sigma moves a plane inside N, class >= 3 on both kernels.
# sigma: x->y, y->xy, t->t, a->b, b->ab.  x,y involutions commuting.
SizeScreen([5000, 24]);
F := FreeGroup("x","y","t","a","b");
x:=F.1; y:=F.2; t:=F.3; a:=F.4; b:=F.5;
sg := w -> MappedWord(w, [x,y,t,a,b], [y, x*y, t, b, a*b]);
orb := function(w)
  return [w, sg(w), sg(sg(w))];
end;
base := [
  x^2, Comm(x,y),
  t^8, a^8, b^8,
  Comm(t,x),
  a^t * a,          # t inverts a; orbit => t inverts b and ab
  a^x / (a*b^2),    # displacement b^2, hoped noncentral in M
  b^x / b,
  Comm(a,b),
  a^4 / t^4,        # tie fourth powers; orbit may force them trivial
  Comm(t^4, a), Comm(t^4, x)
];
r := [];
for w in base do Append(r, orb(w)); od;
G := F/r;
hom := EpimorphismPGroup(G, 2, 5);
P := Image(hom);
Print("size ", Size(P), " class ", NilpotencyClassOfGroup(P),
      " d ", Length(AbelianInvariants(P)), " ab ", AbelianInvariants(P),
      " exp ", Exponent(P), "\n");
imgs := List(GeneratorsOfGroup(G), g -> Image(hom, g));
xx:=imgs[1]; yy:=imgs[2]; tt:=imgs[3]; aa:=imgs[4]; bb:=imgs[5];
Print("orders x y t a b t2 a2 ",
      List([xx,yy,tt,aa,bb,tt^2,aa^2], Order), "\n");
Print("comms [a,x] [a,t] [a2,t] [b2,y] ",
      List([Comm(aa,xx), Comm(aa,tt), Comm(aa^2,tt), Comm(bb^2,yy)], Order), "\n");
C4 := CyclicGroup(IsPcGroup, 4); c4 := MinimalGeneratingSet(C4)[1];
V4 := ElementaryAbelianGroup(IsPcGroup, 4); v4 := MinimalGeneratingSet(V4);
phi := GroupHomomorphismByImages(P, C4, [xx,yy,tt,aa,bb],
        [One(C4), One(C4), c4, One(C4), One(C4)]);
nu := GroupHomomorphismByImages(P, V4, [xx,yy,tt,aa,bb],
        [v4[1], v4[2], One(V4), One(V4), One(V4)]);
Print("phi ", phi <> fail, " nu ", nu <> fail, "\n");
if phi <> fail and nu <> fail then
  Print("|im phi| ", Size(Image(phi)), " |im nu| ", Size(Image(nu)), "\n");
  if Size(Image(phi)) = 4 and Size(Image(nu)) = 4 then
    M := Kernel(phi); N := Kernel(nu);
    Print("|M| ", Size(M), " |N| ", Size(N), " MN ",
          Size(ClosureGroup(M, N)) = Size(P), "\n");
    Print("Mab ", AbelianInvariants(M), " Nab ", AbelianInvariants(N), "\n");
    Print("|M'| ", Size(DerivedSubgroup(M)), " |N'| ", Size(DerivedSubgroup(N)),
          " |P'| ", Size(DerivedSubgroup(P)), "\n");
    Print("class M N P ", NilpotencyClassOfGroup(M), " ",
          NilpotencyClassOfGroup(N), " ", NilpotencyClassOfGroup(P), "\n");
    Print("|Z(M)| ", Size(Centre(M)), " |Z(N)| ", Size(Centre(N)),
          " |Z(P)| ", Size(Centre(P)), "\n");
    ss := GroupHomomorphismByImages(P, P, [xx,yy,tt,aa,bb],
            [yy, xx*yy, tt, bb, aa*bb]);
    Print("sigma bijective ", ss <> fail and IsBijective(ss), "\n");
  fi;
fi;
QUIT;
