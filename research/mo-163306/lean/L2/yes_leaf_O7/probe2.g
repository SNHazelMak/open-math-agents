# O7 probe 2: class >= 3, sigma-closed, t^4 = z0, a^4 = z0.
SizeScreen([4000, 24]);
F := FreeGroup("x","y","t","a","b","c","u","w","z0","z1","z2","p","sa","sb","sc");
x:=F.1; y:=F.2; t:=F.3; a:=F.4; b:=F.5; c:=F.6;
u:=F.7; w:=F.8; z0:=F.9; z1:=F.10; z2:=F.11; p:=F.12;
sa:=F.13; sb:=F.14; sc:=F.15;
cent := [z0, z1, z2, p];
allg := GeneratorsOfGroup(F);
r := [x^2, y^2, t^4/z0, a^4/z0, b^4/z0, c^4/z0,
      u^2, w^2, z0^2, z1^2, z2^2, p^2, sa^2, sb^2, sc^2, Comm(x,y)];
for z in cent do
  for g in allg do
    Add(r, Comm(z, g));
  od;
od;
# w central in N, moved by the three lines
Append(r, [Comm(w,t), Comm(w,a), Comm(w,b), Comm(w,c), Comm(w,u),
           Comm(w,sa), Comm(w,sb), Comm(w,sc),
           Comm(w,x)/z1, Comm(w,y)/z2]);
# u central in M, moved by t
Append(r, [Comm(u,x), Comm(u,y), Comm(u,a), Comm(u,b), Comm(u,c), Comm(u,w),
           Comm(u,sa), Comm(u,sb), Comm(u,sc), Comm(u,t)/z0]);
# derived subgroup of the a,b,c plane
Append(r, [Comm(a,b)/u, Comm(b,c)/u, Comm(c,a)/u]);
# faithful C2^2 action, common multiplier p
Append(r, [Comm(a,x)/p, Comm(a,y)/p, Comm(b,x), Comm(b,y)/p, Comm(c,x)/p, Comm(c,y)]);
# t-action produces noncentral commutators
Append(r, [Comm(a,t)/sa, Comm(b,t)/sb, Comm(c,t)/sc, Comm(t,x), Comm(t,y)]);
# sa,sb,sc: only the cycled triple commutators are nontrivial
Append(r, [Comm(sa,a), Comm(sa,b)/z0, Comm(sa,c),
           Comm(sb,b), Comm(sb,c)/z0, Comm(sb,a),
           Comm(sc,c), Comm(sc,a)/z0, Comm(sc,b)]);
for s in [sa, sb, sc] do
  for g in [x, y, t, u, w, p, sa, sb, sc] do
    Add(r, Comm(s, g));
  od;
od;
G := F/r;
hom := EpimorphismPGroup(G, 2, 6);
P := Image(hom);
Print("size ", Size(P), " class ", NilpotencyClassOfGroup(P),
      " d ", RankPGroup(P), " ab ", AbelianInvariants(P),
      " exp ", Exponent(P), "\n");
imgs := List(GeneratorsOfGroup(G), g -> Image(hom, g));
xx:=imgs[1]; yy:=imgs[2]; tt:=imgs[3]; aa:=imgs[4]; bb:=imgs[5]; cc:=imgs[6];
uu:=imgs[7]; ww:=imgs[8]; zz0:=imgs[9]; zz1:=imgs[10]; zz2:=imgs[11]; pp:=imgs[12];
saP:=imgs[13]; sbP:=imgs[14]; scP:=imgs[15];
Print("orders x y t a u w z0 z1 p sa ",
      List([xx,yy,tt,aa,uu,ww,zz0,zz1,pp,saP], Order), "\n");
Print("comms [w,x] [w,y] [u,t] [sa,b] [a,b] ",
      List([Comm(ww,xx), Comm(ww,yy), Comm(uu,tt), Comm(saP,bb), Comm(aa,bb)], Order), "\n");
D := Subgroup(P, [aa,bb,cc,uu,ww,zz0,zz1,zz2,pp,saP,sbP,scP]);
N := ClosureGroup(D, [tt]);
M := ClosureGroup(D, [xx, yy]);
Print("|D| ", Size(D), " |N| ", Size(N), " |M| ", Size(M),
      " MN=P ", Size(ClosureGroup(M, N)) = Size(P), "\n");
if Size(N) > 1 and Size(M) > 1 then
  Print("P/M ", AbelianInvariants(P/M), " P/N ", AbelianInvariants(P/N), "\n");
  Print("|N'| ", Size(DerivedSubgroup(N)), " |M'| ", Size(DerivedSubgroup(M)),
        " |P'| ", Size(DerivedSubgroup(P)), "\n");
  Print("class N M ", NilpotencyClassOfGroup(N), " ", NilpotencyClassOfGroup(M), "\n");
  Print("N ab ", AbelianInvariants(N), "\nM ab ", AbelianInvariants(M), "\n");
fi;
QUIT;
