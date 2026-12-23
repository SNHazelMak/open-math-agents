# Probe 8: light constructions of order 8192 with the O3 centre module.
# No large p-quotients.
Print("funcs ", IsBound(FromTheLeftCollector), " ", IsBound(SingleCollector), " ",
      IsBound(CentralProduct), " ", IsBound(ExtraspecialGroup), " ",
      IsBound(GroupByRws), "\n");

# Build S = C2^7 with the O3 action of Q = C4 x C2^2, then a class-2 extension
# D of order 512, then P = D rtimes Q of order 8192.
S := ElementaryAbelianGroup(IsPcGroup, 128);
sp := Pcgs(S);
# basis e1 e2 f1 f2 rho z r3 = sp[1..7]
e1 := sp[1]; e2 := sp[2]; f1 := sp[3]; f2 := sp[4]; rho := sp[5]; z := sp[6]; r3 := sp[7];
Q := AbelianGroup(IsPcGroup, [4, 2, 2]);
qp := Pcgs(Q);
t := qp[1]; v := qp[2]; w := qp[3];

# action of Q on S as permutations of the pcgs basis, given by images of basis
Act := function(imgs)
  # imgs is a list of 3 lists (images of basis under t,v,w), each an element of S
  return GroupHomomorphismByImages(Q, AutomorphismGroup(S), [t, v, w],
           List(imgs, im -> GroupHomomorphismByImages(S, S, sp, im)));
end;

# t: e1->e1*e2, e2->e2*rho, others fixed
# v: f1->f1*z, others fixed
# w: f2->f2*z, others fixed
imT := [e1*e2, e2*rho, f1, f2, rho, z, r3];
imV := [e1, e2, f1*z, f2, rho, z, r3];
imW := [e1, e2, f1, f2*z, rho, z, r3];
phi := Act([imT, imV, imW]);
Print("action ", phi <> fail, "\n");
if phi = fail then QUIT; fi;
P0 := SemidirectProduct(Q, phi, S);
Print("P0 |P|=", Size(P0), " class=", NilpotencyClassOfGroup(P0), "\n");

# D0 = image of S, order 128, abelian. Need a nonabelian D of order 512.
# Extend by C2^2 with a commutator in S, Q acting.
# Use a presentation p-quotient at class 3 with many relations so it stays small.
F := FreeGroup("t","v","w","x","y");
ft := F.1; fv := F.2; fw := F.3; fx := F.4; fy := F.5;
Cm := function(a,b) return a^-1*b^-1*a*b; end;
# centre words
beta := Cm(fx, ft);
rhoW := Cm(beta, ft);
zW := Cm(fx, fv); # will retune
rels := [
  ft^4, fv^2, fw^2, fx^2, fy^2,
  Cm(ft, fv), Cm(ft, fw), Cm(fv, fw),
  Cm(fx, fy) * zW^-1,
  # t-action on the Jordan chain: [x,t]=beta is free name; force [beta, t] central and order 2
  Cm(beta, ft) * Cm(Cm(fx, ft), ft)^-1, # tautology, skip
  beta^2, rhoW^2, zW^2,
  Cm(beta, fv), Cm(beta, fw), Cm(beta, fx), Cm(beta, fy),
  Cm(rhoW, ft), Cm(rhoW, fv), Cm(rhoW, fw), Cm(rhoW, fx), Cm(rhoW, fy),
  Cm(zW, ft), Cm(zW, fv), Cm(zW, fw), Cm(zW, fx), Cm(zW, fy),
  # v,w act trivially on x's Jordan partner and on y except commutators we set
  Cm(fx, fw),
  Cm(fy, ft) * zW^-1,
  Cm(fy, fv),
  Cm(fy, fw) * rhoW^-1
];
G := F / rels;
ep := EpimorphismPGroup(G, 2, 3);
QQ := Image(ep);
Print("pres |P|=", Size(QQ), " d=", RankPGroup(QQ), " class=", NilpotencyClassOfGroup(QQ), "\n");
Print("DONE8\n");
QUIT;
