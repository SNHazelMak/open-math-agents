# U1 verifier (independent): local facts 1,2,(3), §1 bound, and rank-two chain predictions.
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
ScreenSelfTest();;
SizeScreen([200,40]);;
VF := 0;;
Need := function(t, why) if not t then VF := VF + 1; Print("VFAIL ", why, "\n"); fi; end;;
IsTwoPow := n -> n = 2^LogInt(n,2);;
Short := function(inv, m) return Number(inv, q -> q <= m); end;;
Disp := function(r, x) return x^-1 * Image(r, x); end;;

EdgeData := function(G, m)
  local B, Z, E, N, S, K, W, C;
  B := AutomorphismGroup(G);
  if not IsTwoPow(Size(B)) then return fail; fi;
  Z := Centre(G); E := Exponent(Z);
  N := Omega(Z, 2, LogInt(m,2)); S := Omega(Z, 2, 1);
  K := B;
  for N in GeneratorsOfGroup(N) do K := Stabilizer(K, N, OnPoints); od;
  N := Omega(Z, 2, LogInt(m,2));
  W := Intersection(Centre(B), K);
  return rec(B:=B, Z:=Z, E:=E, N:=N, S:=S, K:=K, W:=W);
end;;

# U' fixed points of B on N and W; returns c and r for the successor centre
SuccCentre := function(d, m)
  local U, Uinv, Winv;
  U := Subgroup(d.N, Filtered(Elements(d.N), z -> ForAll(GeneratorsOfGroup(d.B), b -> Image(b,z)=z)));
  Uinv := AbelianInvariants(U); Winv := AbelianInvariants(d.W);
  return rec(U:=U, c := Short(Uinv,m)+Short(Winv,m), r := Length(Uinv)+Length(Winv), Uinv:=Uinv, Winv:=Winv);
end;;

MakeSucc := function(d)
  local iso, Bp, gens, acts, AN, phi, Y, pc, Yp, e1, e2;
  iso := IsomorphismPcGroup(d.B); Bp := Image(iso);
  gens := GeneratorsOfGroup(Bp);
  AN := AutomorphismGroup(d.N);
  acts := List(gens, g -> GroupHomomorphismByImages(d.N, d.N, GeneratorsOfGroup(d.N),
            List(GeneratorsOfGroup(d.N), z -> Image(PreImagesRepresentative(iso,g), z))));
  phi := GroupHomomorphismByImages(Bp, AN, gens, acts);
  Y := SemidirectProduct(Bp, phi, d.N);
  pc := IsomorphismPcGroup(Y); Yp := Image(pc);
  e1 := x -> Image(pc, Image(Embedding(Y,1), Image(iso, x)));
  e2 := z -> Image(pc, Image(Embedding(Y,2), z));
  return rec(Y:=Yp, embB:=e1, embN:=e2);
end;;

stats := rec(inputs:=0, hyp:=0, w2:=0, cElts:=0, rank2:=0, triv:=0, nontriv:=0, withS:=0, chains:=0, chainHyp:=0, theta:=0);;

for m in [2,4] do
 for n in [8,16,32,64,128] do
  for G in AllSmallGroups(n) do
   if IsAbelian(G) then continue; fi;
   if n = 128 and not (Length(AbelianInvariants(Centre(G))) = 2 and Exponent(Centre(G)) > m) then continue; fi;
   d := EdgeData(G, m);
   if d = fail then continue; fi;
   stats.inputs := stats.inputs + 1;
   # §1: element order bounded by displacement exponent; exponent of succ centre <= E
   for rho in Elements(d.W) do
     Need(ForAll(Elements(G), x -> Disp(rho,x) in d.Z), "W displacement central");
     Need(Order(rho) <= Exponent(Subgroup(d.Z, List(Elements(G), x->Disp(rho,x)))), "sec1 order bound");
   od;
   hypX := d.E > m and Exponent(d.W) = d.E;
   if hypX then
   stats.hyp := stats.hyp + 1;
   # facts 1 and 2
   for rho in Elements(d.W) do
     if Order(rho) <= 2 then
       stats.w2 := stats.w2 + 1;
       Need(ForAll(Elements(G), x -> Disp(rho,x) in d.S), "fact1 elementary displacement");
     fi;
     Need(ForAll(Elements(G), x -> Disp(rho^m,x) in Group(List(Elements(d.Z), z->z^m), One(G))), "fact2 power displacement");
     Need(ForAll(Filtered(Elements(G), x -> x^m = One(G)), x -> Image(rho^m, x) = x), "fact2 fixes m-torsion");
   od;
   # (3)
   C := Centralizer(d.B, d.K);
   Need(ForAll(GeneratorsOfGroup(C), c -> ForAll(GeneratorsOfGroup(d.S), z -> Image(c,z)=z)), "(3a)");
   if Size(C) <= 2^14 then
     for c in Elements(C) do
       stats.cElts := stats.cElts + 1;
       if Order(c) <= 2 then Need(c in d.K, "(3b)"); fi;
     od;
   fi;
   Need(Set(Filtered(Elements(Centre(d.B)), x->Order(x)<=2)) = Set(Filtered(Elements(d.W), x->Order(x)<=2)), "(3c)");
   fi;
   # rank two chain
   if Length(AbelianInvariants(d.Z)) <> 2 or d.E <= m or Short(AbelianInvariants(d.Z), m) <> 1 then continue; fi;
   if Size(Group(List(Elements(d.Z), x->x^(d.E/2)), One(G))) <> 2 then continue; fi;
   stats.rank2 := stats.rank2 + 1;
   w := First(Elements(d.S), z -> z <> One(G) and z in Group(List(Elements(d.Z), x->x^(d.E/2)), One(G)));
   u := First(Elements(d.S), z -> z <> One(G) and z <> w);
   Need(Size(Group(List(Elements(d.Z), x->x^(d.E/2)), One(G))) = 2, "Z^{E/2} order two");
   chi := ForAny(GeneratorsOfGroup(d.B), b -> Image(b,u) <> u);
   sc := SuccCentre(d, m);
   if not chi then
     stats.triv := stats.triv + 1;
     if hypX then Need(m > 2 and sc.c >= 3, "trivial action c_{i+1}>=3"); fi;
     Print("triv ", IdGroup(G), " m=", m, " hypX=", hypX, " succ U=", sc.Uinv, " W=", sc.Winv, "\n");
     continue;
   fi;
   stats.nontriv := stats.nontriv + 1;
   if Size(d.B) > 2^16 then Print("skip bigB ", IdGroup(G), "\n"); continue; fi;
   s := First(Elements(d.B), b -> b^m = One(d.B) and Image(b,u) <> u);
   if s = fail then Print("nontriv no s ", IdGroup(G), " m=", m, "\n"); continue; fi;
   stats.withS := stats.withS + 1;
   if Size(d.N) * Size(d.B) > 2^13 then Print("skip big ", IdGroup(G), " m=", m, " |Y|=", Size(d.N)*Size(d.B), "\n"); continue; fi;
   Y := MakeSucc(d);
   stats.chains := stats.chains + 1;
   dY := EdgeData(Y.Y, m);
   Need(dY <> fail, "Aut Y 2-group");
   if dY = fail then continue; fi;
   hypY := dY.E > m and Exponent(dY.W) = dY.E;
   scT := SuccCentre(dY, m);
   Print("chain ", IdGroup(G), " m=", m, " |Y|=", Size(Y.Y), " |AutY|=", Size(dY.B), " ZY=", AbelianInvariants(dY.Z),
         " hypX=", hypX, " hypY=", hypY, " T-centre U=", scT.Uinv, " W=", scT.Winv, " cT=", scT.c, "\n");
   if hypY and hypX then stats.chainHyp := stats.chainHyp + 1; Need(scT.c >= 2, "nontrivial: c_{i+2}>=2"); fi;
   # universal character property on Y
   SY := Omega(Centre(Y.Y), 2, 1);
   gens := GeneratorsOfGroup(Y.Y);
   invs := Filtered(Elements(Y.Y), y -> y^2 = One(Y.Y));
   pats := fail;
   for z in Filtered(Elements(SY), z -> z <> One(Y.Y)) do
     P := Set(Filtered(List(invs, y -> List(gens, g -> Comm(y,g))), L -> ForAll(L, c -> c = One(Y.Y) or c = z)),
              L -> List(L, c -> Position([One(Y.Y), z], c) - 1));
     if pats = fail then pats := P; else pats := Intersection(pats, P); fi;
   od;
   pats := Filtered(pats, L -> ForAny(L, x -> x <> 0));
   Print("  universal rows=", Length(pats), "\n"); if hypX then Need(Length(pats) = 1, "unique universal character"); fi;
   if Length(pats) = 1 then
     stats.theta := stats.theta + 1;
     th := GroupHomomorphismByImages(Y.Y, CyclicGroup(IsPermGroup, 2), gens, List(pats[1], e -> (1,2)^e));
     Need(th <> fail, "theta homomorphism");
     Need(ForAll(GeneratorsOfGroup(Centre(Y.Y)), z -> Image(th,z) = ()), "theta kills centre");
     Need(Image(th, Y.embB(s)) = (1,2), "theta detects s");
     Need(ForAll(GeneratorsOfGroup(dY.B), a -> ForAll(gens, g -> Image(th, Image(a,g)) = Image(th,g))), "theta invariant");
     Need(Image(th, Y.embN(u)) = (), "theta kills module");
   fi;
  od;
 od;
od;
Print(stats, "\n");
if VF = 0 then Print("U1 VERIFIER PASS\n"); else Print("U1 VERIFIER FAILURES ", VF, "\n"); fi;
QUIT_GAP(0);



