# Probe 11: D nonabelian order 512 with the O3 module, P = D rtimes Q order 8192.
# Several actions of Q on the two extra generators; report M/N/G invariants.

Build := function(name, xt, xv, xw, yt, yv, yw, comm)
  local S, sp, e1, e2, f1, f2, rho, z, r3, X, SX, eS, eX, x, sgens, zS, autoY, Y, eSX, y,
        K, eK, kS, kx, ky, gensK, Aelts, autos, A, Q, qgens, imgs, phi, P, embQ, embK,
        t, v, w, DD, M, N, Gs, Inv, g;
  S := ElementaryAbelianGroup(IsPcGroup, 128);
  sp := Pcgs(S);
  e1 := sp[1]; e2 := sp[2]; f1 := sp[3]; f2 := sp[4]; rho := sp[5]; z := sp[6]; r3 := sp[7];
  X := CyclicGroup(IsPcGroup, 2);
  SX := DirectProduct(S, X);
  eS := Embedding(SX, 1); eX := Embedding(SX, 2);
  x := Image(eX, MinimalGeneratingSet(X)[1]);
  sgens := List(sp, s -> Image(eS, s));
  zS := Image(eS, z);
  # y acts on SX by x |-> x*comm(S-element index), fixing S
  autoY := GroupHomomorphismByImages(SX, SX,
              Concatenation(sgens, [x]),
              Concatenation(sgens, [x * sgens[comm]]));
  if autoY = fail or Order(autoY) <> 2 then
    Print(name, " bad y-auto\n"); return fail;
  fi;
  Y := CyclicGroup(IsPcGroup, 2);
  phi := GroupHomomorphismByImages(Y, Group(autoY), MinimalGeneratingSet(Y), [autoY]);
  K0 := SemidirectProduct(Y, phi, SX);
  # rename
  eY := Embedding(K0, 1); eSX := Embedding(K0, 2);
  y := Image(eY, MinimalGeneratingSet(Y)[1]);
  x := Image(eSX, x);
  sgens := List(sgens, s -> Image(eSX, s));
  # now define Q-action on K0
  # basis of K0 we will map: sgens (7) + x + y
  gensK := Concatenation(sgens, [x, y]);
  # images under t,v,w
  # S-action: t: e1->e1*e2, e2->e2*rho; v: f1->f1*z; w: f2->f2*z
  imS_t := [sgens[1]*sgens[2], sgens[2]*sgens[5], sgens[3], sgens[4], sgens[5], sgens[6], sgens[7]];
  imS_v := [sgens[1], sgens[2], sgens[3]*sgens[6], sgens[4], sgens[5], sgens[6], sgens[7]];
  imS_w := [sgens[1], sgens[2], sgens[3], sgens[4]*sgens[6], sgens[5], sgens[6], sgens[7]];
  mk := function(imS, ix, iy)
    return Concatenation(imS, [x * sgens[ix], y * sgens[iy]]);
  end;
  aT := GroupHomomorphismByImages(K0, K0, gensK, mk(imS_t, xt, yt));
  aV := GroupHomomorphismByImages(K0, K0, gensK, mk(imS_v, xv, yv));
  aW := GroupHomomorphismByImages(K0, K0, gensK, mk(imS_w, xw, yw));
  if aT = fail or aV = fail or aW = fail then
    Print(name, " bad Q-auto ", aT<>fail, aV<>fail, aW<>fail, "\n"); return fail;
  fi;
  if Order(aT) <> 4 or Order(aV) <> 2 or Order(aW) <> 2 then
    Print(name, " bad orders ", Order(aT), " ", Order(aV), " ", Order(aW), "\n"); return fail;
  fi;
  if aT*aV <> aV*aT or aT*aW <> aW*aT or aV*aW <> aW*aV then
    Print(name, " actions do not commute\n"); return fail;
  fi;
  A := Group(aT, aV, aW);
  Q := AbelianGroup(IsPcGroup, [4, 2, 2]);
  qgens := MinimalGeneratingSet(Q);
  imgs := [];
  usedV := false;
  for g in qgens do
    if Order(g) = 4 then Add(imgs, aT);
    elif not usedV then Add(imgs, aV); usedV := true;
    else Add(imgs, aW); fi;
  od;
  phi := GroupHomomorphismByImages(Q, A, qgens, imgs);
  if phi = fail then Print(name, " phi fail\n"); return fail; fi;
  P := SemidirectProduct(Q, phi, K0);
  embQ := Embedding(P, 1); embK := Embedding(P, 2);
  # recover t,v,w in P
  t := Image(embQ, First(qgens, g -> Order(g) = 4));
  # the two order-2 gens: match by which image we assigned
  v := fail; w := fail;
  usedV := false;
  for g in qgens do
    if Order(g) = 2 and not usedV then v := Image(embQ, g); usedV := true;
    elif Order(g) = 2 then w := Image(embQ, g); fi;
  od;
  DD := Image(embK, K0);
  M := ClosureGroup(DD, v);
  M := ClosureGroup(M, w);
  N := ClosureGroup(DD, t);
  Gs := [ClosureGroup(N, v), ClosureGroup(N, w), ClosureGroup(N, v*w)];
  Inv := function(X)
    return [Size(X), AbelianInvariants(X), Size(Centre(X)), Size(DerivedSubgroup(X)),
            NilpotencyClassOfGroup(X), Exponent(X), RankPGroup(X)];
  end;
  Print(name, " |P|=", Size(P), " d=", RankPGroup(P), " cl=", NilpotencyClassOfGroup(P),
        " |D|=", Size(DD), " Dabel=", IsAbelian(DD), " |ZD|=", Size(Centre(DD)),
        " |ZP|=", Size(Centre(P)), "\n");
  Print("  M ", Inv(M), "\n");
  Print("  N ", Inv(N), "\n");
  Print("  G ", List(Gs, Inv), "\n");
  Print("  eqMN ", Inv(M) = Inv(N), " eqG ", Inv(Gs[1]) = Inv(Gs[2]) and Inv(Gs[1]) = Inv(Gs[3]), "\n");
  if Inv(M) = Inv(N) then
    Print("  CODE ", CodePcGroup(P), "\n");
  fi;
  return P;
end;

Print("=== variants ===\n");
# comm = index of [x,y] in sgens: 6 = z
# xt,xv,xw,yt,yv,yw = index of S-factor multiplied (7 = r3 fixed by all, so trivial action if we use a fixed element)
# use 5=rho, 6=z, 7=r3 which are fixed by Q, so multiplication by them always gives an auto of order dividing 2
# t has order 4, so t(x)=x*s requires s fixed by t and s^4=1 (automatic) and the order of aT is 4 from the S-action.
Build("triv", 7, 7, 7, 7, 7, 7, 6);
Build("x-by-z", 6, 7, 7, 7, 7, 7, 6);
Build("y-by-rho", 7, 7, 7, 5, 7, 7, 6);
Build("cross", 6, 7, 7, 5, 6, 7, 6);
Build("bothz", 6, 6, 7, 6, 7, 6, 5);
Print("DONE11\n");
QUIT;
