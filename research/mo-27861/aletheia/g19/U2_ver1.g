# Run in g19. Independent checks first, then light versions of U2 checks 1-5.
CheckCover := function(P, N)
  local pi, Q, AP, gs, qs, auts, sig, Z, C, r, q, I, S, i,
        missing, B, T, ep, ea, c, t, twist, T2, imgs;
  pi := NaturalHomomorphismByNormalSubgroup(P,N);
  Q := Image(pi); AP := AutomorphismGroup(P);
  gs := GeneratorsOfGroup(P); qs := AsList(Q); Z := Center(Q);
  C := Filtered(AsList(AutomorphismGroup(Q)), a ->
                ForAll(qs, q -> Image(a,q)*q^-1 in Z));
  auts := AsList(AP);
  sig := List(auts, a -> List(gs,x -> Image(pi,Image(a,x))));
  r := Length(Positions(sig, List(gs,x -> Image(pi,x))));
  missing := Filtered(C,a -> not List(gs,x -> Image(a,Image(pi,x))) in sig);
  if not IsEmpty(missing) then
    Print("missing Aut_c: ",IdGroup(P)," N ",GeneratorsOfGroup(N),
          " Q ",IdGroup(Q)," count ",Length(missing),"\n");
  fi;
  # Brute-force matching defining pairs; encode beta by its inverse in GAP.
  I := IsomorphismPermGroup(AP); B := DirectProduct(Q,Image(I));
  ep := Embedding(B,1); ea := Embedding(B,2);
  S := [];
  for q in qs do
    for i in Positions(sig,List(gs,x -> q*Image(pi,x)*q^-1)) do
      Add(S, Image(ep,q)*Image(ea,Image(I,auts[i]^-1)));
    od;
  od;
  T := Subgroup(B,S); t := RestrictedMapping(Projection(B,1),T);
  if Size(T)<>Length(S) or Size(T)<>Size(Q)*r or Image(t)<>Q or
     not IsSubgroup(Center(T),Image(ep,Z)) then Error("A1/A2"); fi;
  # Test Phi and also an arbitrary twist on every pair as sets, not via Aut(T).
  for c in C do
    imgs := Set(S,g -> Image(ep,Image(c,Image(t,g))) *
                        Image(ea,Image(Projection(B,2),g)));
    if imgs<>Set(S) then Error("A3"); fi;
  od;
  for twist in GeneratorsOfGroup(AutomorphismGroup(Q)) do
    T2 := [];
    for q in qs do
      for i in Positions(sig,List(gs,x -> Image(twist^-1,q*Image(twist,Image(pi,x))*q^-1))) do
        Add(T2, Image(ep,q)*Image(ea,Image(I,auts[i]^-1)));
      od;
    od;
    if Set(T2)<>Set(S,g -> Image(ep,Image(twist,Image(t,g))) *
                            Image(ea,Image(Projection(B,2),g))) then Error("twist"); fi;
  od;
  # Alternative directness test: search for a normal complement explicitly.
  if Size(T)<=96 and IsSubgroup(Center(P),N) and
     not ForAny(NormalSubgroups(T),U -> Size(U)=Size(Q) and Image(t,U)=Q)
     then Error("central kernel"); fi;
  return [1, Length(C), Minimum(1,Length(missing)), Minimum(1,Size(Z)-Size(Image(pi,Center(P))))];
end;;

TestSample := function()
  local id, P, N, tot, new;
  tot := [0,0,0,0];
  for id in [[1,1],[3,1],[4,1],[6,1],[8,3],[10,1],[12,3],[12,4],[16,7],[24,12],[32,6]] do
    P := SmallGroup(id);
    for N in NormalSubgroups(P) do
      tot := tot + CheckCover(P,N);
    od;
  od;
  Print("Edge cases: [covers, maps, missing lift, center not onto] ",tot,"\n");
  new := [0,0,0,0];
  for P in AllSmallGroups(32,IsAbelian,false) do
    for N in NormalSubgroups(P) do
      if Size(N)=2 and IdGroup(P/N)=[16,3] then new := new + CheckCover(P,N); fi;
    od;
  od;
  Print("Order 32 onto (16,3): ",new,"\n");
  if new{[1,2,3]}<>[14,224,3] or tot[4]=0 then Error("negative controls"); fi;
end;;
TestSample();

# K is the affine group with complement diag(d, +/-d), d signed
# permutation matrices in dimension two over F_3. Swapping blocks induces
# a non-inner central automorphism of the residual quotient.
ExampleK := function()
  local V, d, s, e, w, K, D, rho, Q, a, swap, inn, A, r;
  V := [(1,2,3),(4,5,6),(7,8,9),(10,11,12)];
  d := (2,3)(8,9);
  s := (1,4)(2,5)(3,6)(7,10)(8,11)(9,12);
  e := (8,9)(11,12);
  w := (1,7)(2,8)(3,9)(4,10)(5,11)(6,12);
  K := Group(Concatenation(V,[d,s,e]));
  D := Last(LowerCentralSeries(K));
  rho := NaturalHomomorphismByNormalSubgroup(K,D); Q := Image(rho);
  a := GroupHomomorphismByImages(K,K,GeneratorsOfGroup(K),List(GeneratorsOfGroup(K),x -> x^w));
  swap := InducedAutomorphism(rho,a);
  inn := Group(List(GeneratorsOfGroup(Q),x -> InnerAutomorphism(Q,x)));
  if Size(K)<>1296 or Size(Center(K))<>1 or Size(D)<>81 or IdGroup(Q)<>[16,11] or
     not IsBijective(a) or swap in inn or
     not ForAll(AsList(Q),x -> x^-1*Image(swap,x) in Center(Q)) then Error("K"); fi;
  A := AutomorphismGroup(K);
  r := GroupHomomorphismByImages(A,AutomorphismGroup(Q),GeneratorsOfGroup(A),
          List(GeneratorsOfGroup(A),b -> InducedAutomorphism(rho,b)));
  if Size(Kernel(r))*Size(inn)<>Size(K) then Error("kernel not inner"); fi;
  Print("Extra K: |K|=",Size(K)," |Aut K|=",Size(A)," |ker r|=",Size(Kernel(r)),
        " |Inn Q|=",Size(inn)," Q=",IdGroup(Q)," swap central outer: PASS\n");
end;;
ExampleK();

U2_Q := [[8,3],[8,4]];; U2_ORDERS := [16];; U2_MAXT := 1024;;
Read("U2_driver.g");
for par in [[[16,3],[32,5]],[[16,8],[32,9]],[[27,3],[81,3]],[[27,4],[81,3]],[[16,3],[64,4]],[[8,4],[64,15]]] do
  Qv := SmallGroup(par[1]); AQv := AutomorphismGroup(Qv);
  Pv := SmallGroup(par[2]);
  piv := GQuotients(Pv,Qv)[1];
  vr := U2LocalTest(Qv,AQv,U2Inn(Qv,AQv),U2Autc(Qv,AQv),Pv,Kernel(piv),piv,1024);
  if not (vr.order and vr.A1 and vr.A1lift and vr.A2=true and vr.mono=true)
     or ((vr.directP or vr.centralN) and not vr.directT) then Error("local rerun"); fi;
  if par[2]=[32,5] and vr.autcP then Error("missing lift control"); fi;
  Print("Local rerun ",IdGroup(Pv)," -> ",par[1]," |T|=",vr.sizeT," PASS\n");
od;
src := StringFile("U2_check4.g");;
Read(InputTextString(src{[1..PositionSublist(src,"U2GroupTest([72,40]")-1]}));
U2GroupTest([72,40],[16]);
U2GroupTest([72,41],[16]);
Print("U2 VERIFIER DONE\n");
QUIT_GAP(0);
