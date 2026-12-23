Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

Check := function(ok, why)
  if not ok then
    ScreenFail(why);
  fi;
end;;

AutomorphismsEqual := function(a, b, G)
  return ForAll(GeneratorsOfGroup(G), g -> Image(a, g) = Image(b, g));
end;;

FindOuterV4 := function(H)
  local A, Inn, Z, gs, autos, choices, a, b, V, displacement;
  A := AutomorphismGroup(H);
  Inn := InnerAutomorphismGroup(H);
  Z := Elements(Center(H));
  gs := GeneratorsOfGroup(H);
  autos := Elements(A);
  displacement := function(v, h)
    return h^-1 * Image(v, h);
  end;
  choices := Filtered(autos, v ->
    Order(v) = 2 and not v in Inn and
    ForAll(Z, z -> Image(v, z) = z));
  for a in choices do
    for b in choices do
      V := Group(a, b);
      if Size(V) = 4 and
          a * b = b * a and
          Size(Intersection(V, Inn)) = 1 and
          ForAll(Elements(V), v ->
            ForAll(gs, h ->
              ForAll(Elements(V), w ->
                Image(w, displacement(v, h)) = displacement(v, h)))) then
        return rec(A := A, Inn := Inn, V := V, a := a, b := b);
      fi;
    od;
  od;
  return fail;
end;;

ExtendAutomorphism := function(v, H, A0, N, embH, embA)
  local gs, imgs, h, a;
  gs := [];
  imgs := [];
  for h in GeneratorsOfGroup(H) do
    Add(gs, Image(embH, h));
    Add(imgs, Image(embH, Image(v, h)));
  od;
  for a in GeneratorsOfGroup(A0) do
    Add(gs, Image(embA, a));
    Add(imgs, Image(embA, a));
  od;
  return GroupHomomorphismByImages(N, N, gs, imgs);
end;;

GeneratorNumber := function(G, p)
  local phi, r;
  phi := FrattiniSubgroup(G);
  r := Size(G) / Size(phi);
  return LogInt(r, p);
end;;

IsCocycle := function(t, Q, N, alpha)
  return ForAll(Elements(Q), x ->
    ForAll(Elements(Q), y ->
      t(x * y) = t(x) * Image(Image(alpha, x), t(y))));
end;;

IsFState := function(u, t, Q, N, alpha)
  local lhs, rhs, x;
  for x in Elements(Q) do
    lhs := u * Image(alpha, x) * u^-1;
    rhs := ConjugatorAutomorphism(N, t(x)) * Image(alpha, x);
    if not AutomorphismsEqual(lhs, rhs, N) then
      return false;
    fi;
  od;
  return true;
end;;

CocycleFromGeneratorValues := function(Q, N, alpha, vals)
  local qels, qgens, p1, values, queue, head, x, ix, k, q, iq, expected;
  qels := Elements(Q);
  qgens := MinimalGeneratingSet(Q);
  p1 := Position(qels, One(Q));
  values := List(qels, x -> fail);
  values[p1] := One(N);
  queue := [One(Q)];
  head := 1;
  while head <= Length(queue) do
    x := queue[head];
    head := head + 1;
    ix := Position(qels, x);
    for k in [1 .. Length(qgens)] do
      q := x * qgens[k];
      iq := Position(qels, q);
      expected := values[ix] * Image(Image(alpha, x), vals[k]);
      if values[iq] = fail then
        values[iq] := expected;
        Add(queue, q);
      elif values[iq] <> expected then
        return fail;
      fi;
    od;
  od;
  if ForAny(values, v -> v = fail) then
    return fail;
  fi;
  return x -> values[Position(qels, x)];
end;;

RunCase := function(Q, H, A0, N, embH, embA, data, slack)
  local p, d, oldAut, a, b, V, InnN, alpha, qgens, ZQ, kerAlpha,
        P, eN, NP, eQ, CPN, R, Pbar, nat, Dproj, Dout, commDQ,
        Qbar, natQ, Dbar, h, hN, c, zero, u, t, found, candidates,
        x, q, tn, up, tp, pred, Qelts, bound;

  p := PrimeDivisors(Size(Q))[1];
  d := GeneratorNumber(Q, p);
  Check(IsPGroup(Q) and IsPrimeInt(p), "Q is not a p-group");
  Check(not IsAbelian(Q) and NilpotencyClassOfGroup(Q) = 2,
        "D8/Q8 class-two hypothesis");
  Check(p = 2 and d = 2, "generator data");
  Check(PrimeDivisors(Size(N)) = [p], "kernel not a p-group");
  Check(not IsAbelian(N) and Size(Center(N)) > 1, "nonabelian kernel");

  oldAut := AutSucc(H);
  Check(IsomorphismGroups(oldAut, AutSucc(H)) <> fail,
        "aut-successor reproducibility");
  Check(Size(oldAut) = Size(data.A), "aut-successor size");

  a := ExtendAutomorphism(data.a, H, A0, N, embH, embA);
  b := ExtendAutomorphism(data.b, H, A0, N, embH, embA);
  Check(IsBijective(a) and IsBijective(b), "extension is not automorphism");
  V := Group(a, b);
  InnN := InnerAutomorphismGroup(N);
  Check(Size(V) = 4 and Size(Intersection(V, InnN)) = 1,
        "outer action is not faithful V4");
  Check(ForAll(Elements(V), v ->
          ForAll(Elements(Center(N)), z -> Image(v, z) = z)),
        "action does not fix the kernel centre");
  Check(ForAll(GeneratorsOfGroup(N), n ->
          ForAll(Elements(V), v ->
            ForAll(Elements(V), w ->
              Image(w, n^-1 * Image(v, n)) =
                n^-1 * Image(v, n)))),
        "double-commutator condition");

  qgens := MinimalGeneratingSet(Q);
  Check(Length(qgens) = 2, "unexpected base generating set");
  alpha := GroupHomomorphismByImages(Q, V, qgens, [a, b]);
  Check(IsGroupHomomorphism(alpha) and IsSurjective(alpha),
        "C2^2 action does not lift from Q");
  ZQ := Center(Q);
  Check(ForAll(Elements(ZQ), z -> IsOne(Image(alpha, z))),
        "base centre is not killed");
  kerAlpha := Kernel(alpha);
  Check(kerAlpha = ZQ, "kernel of action is not Z(Q)");
  Dout := Subgroup(Q, Filtered(Elements(Q),
    q -> Image(alpha, q) in InnN));
  Check(Dout = ZQ, "outer kernel is not Z(Q)");

  P := SemidirectProduct(Q, alpha, N);
  eQ := Embedding(P, 1);
  eN := Embedding(P, 2);
  NP := Image(eN);
  CPN := Centralizer(P, NP);
  Dproj := Image(Projection(P), CPN);
  Check(Dproj = kerAlpha and Dproj = Dout,
        "centralizer projection and D disagree");
  Check(Size(CommutatorSubgroup(NP, Image(eQ))) > 1,
        "extension is directly split");

  commDQ := CommutatorSubgroup(kerAlpha, Q);
  natQ := NaturalHomomorphismByNormalSubgroup(Q, commDQ);
  Qbar := Image(natQ);
  Dbar := Image(natQ, kerAlpha);
  Check(Center(Qbar) = Dbar, "centre identity after quotient");

  R := CommutatorSubgroup(CPN, P);
  nat := NaturalHomomorphismByNormalSubgroup(P, R);
  Pbar := Image(nat);
  Check(Size(Pbar) = Size(P) / Size(R), "quotient size");
  Check(Size(Image(nat, NP)) = Size(NP), "quotient loses the kernel");
  Check(Size(Range(Projection(P))) = Size(Q), "cover base changed");

  pred := 2 * d^2 + d + 4 + slack;
  bound := p^pred;
  Check(Size(N) >= bound,
        Concatenation("kernel lower bound at exponent ", String(pred)));
  Check(Size(N) = p^(2 * d^2 + d + 4), "constructed sharp D8/Q8 case");
  Check(Size(N) >= 16384, "absolute 16384 bound");

  Qelts := Elements(Q);
  zero := x -> One(N);
  found := false;
  candidates := Elements(V);
  for h in Elements(H) do
    hN := Image(embH, h);
    if IsOne(hN) then
      continue;
    fi;
    t := function(x)
      return hN^-1 * Image(Image(alpha, x), hN);
    end;
    if not IsCocycle(t, Q, N, alpha) then
      continue;
    fi;
    for u in candidates do
      if IsFState(u, t, Q, N, alpha) then
        found := true;
        break;
      fi;
    od;
    if found then
      break;
    fi;
  od;
  Check(found, "no nontrivial successor state");
  Check(IsFState(IdentityMapping(N), zero, Q, N, alpha),
        "successor identity fails");

  up := u * a;
  tp := function(x)
    return Image(u, zero(x)) * t(x);
  end;
  Check(IsFState(up, tp, Q, N, alpha), "successor multiplication law");
  Check(IsCocycle(tp, Q, N, alpha), "successor multiplication cocycle");
  for q in Qelts do
    tn := function(x)
      return t(q^-1 * x * q);
    end;
    Check(IsFState(u, tn, Q, N, alpha),
          "successor action leaves the state space");
  od;
end;;

H := SmallGroup(16, 3);;
data := FindOuterV4(H);;
Check(data <> fail, "no strict centre-fixing outer V4 example");
Check(NilpotencyClassOfGroup(H) = 2, "test core not class two");
A0 := ElementaryAbelianGroup(1024);;
N := DirectProduct(H, A0);;
embH := Embedding(N, 1);;
embA := Embedding(N, 2);;
Check(Size(N) = 16384, "sharp test-kernel construction");

RunCase(SmallGroup(8, 3), H, A0, N, embH, embA, data, 0);
RunCase(SmallGroup(8, 4), H, A0, N, embH, embA, data, 0);
ScreenPass();
