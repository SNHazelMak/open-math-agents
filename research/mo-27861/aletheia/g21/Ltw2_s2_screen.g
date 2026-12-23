Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# Construct F independently as all automorphisms of P x A over A.
# Stabilize the labelled fibres, not merely the kernel or the partition.
LtwStep := function(P, A, B)
  local D, pts, iP, iA, qP, qA, labels, F, ZP, I, M, fixes, MF, W,
        lift, predicted, y, moved, outer, actual, label, next, torsion;
  label := Concatenation(" P=", String(IdGroup(P)), " A=", String(IdGroup(A)));
  D := DirectProduct(P,A);
  pts := AsList(D);
  iP := Embedding(D,1); iA := Embedding(D,2);
  qP := Projection(D,1); qA := Projection(D,2);
  labels := List(pts, x -> Position(AsList(A), Image(qA,x)));
  F := Stabilizer(Action(AutomorphismGroup(D),pts),labels,Permuted);
  ZP := Center(P);
  I := InnerAutomorphismsAutomorphismGroup(B);
  M := AllHomomorphisms(A,ZP);
  fixes := function(b,m)
    return ForAll(GeneratorsOfGroup(A), a -> Image(b,Image(m,a)) = Image(m,a));
  end;
  MF := Filtered(M, m -> ForAll(GeneratorsOfGroup(B), b -> fixes(b,m)));
  W := Subgroup(B,Filtered(AsList(Center(B)), b -> ForAll(M,m -> fixes(b,m))));
  if Size(F) <> Length(M)*Size(B) then
    ScreenFail(Concatenation("over-A automorphism count",label));
  fi;
  lift := function(mw)
    return PermList(List(pts, x -> Position(pts,
      Image(iP,Image(mw[2],Image(qP,x))*Image(mw[1],Image(qA,x))) *
      Image(iA,Image(qA,x)))));
  end;
  predicted := Set(Cartesian(MF,AsList(W)),lift);
  if Length(predicted) <> Length(MF)*Size(W) or predicted <> AsSet(Center(F)) then
    ScreenFail(Concatenation("center as embedded direct product",label));
  fi;

  # Count fixed cosets of Z(P) without using the product-size formula.
  y := Number(AsList(P),p -> ForAll(GeneratorsOfGroup(B),
    b -> p^-1 * Image(b,p) in ZP)) / Size(ZP);
  if y <> Size(Intersection(I,W)) then
    ScreenFail(Concatenation("inner overlap",label));
  fi;
  moved := Length(M)/Length(MF);
  outer := Index(B,ClosureGroup(I,W));
  actual := Index(F,Center(F))/Index(P,ZP);
  if actual <> moved*outer/y then
    ScreenFail(Concatenation("inner ratio",label," observed=",String(actual),
      " moved=",String(moved)," outer=",String(outer)," Y=",String(y)));
  fi;
  torsion := Filtered(AsList(ZP), z -> z^Exponent(A) = One(P));
  if (moved > 1) <> ForAny(torsion,z ->
      ForAny(GeneratorsOfGroup(B),b -> Image(b,z) <> z)) then
    ScreenFail(Concatenation("moved central torsion",label));
  fi;
  next := fail;
  if Size(F) <= 32 and IsPGroup(F) then next := IdGroup(F); fi;
  return rec(target:=next, twist:=IdGroup(A), moved:=moved, outer:=outer,
    y:=y, change:=SignInt(NumeratorRat(actual-1)), reduced:=Size(W)<Size(Center(B)));
end;;

LtwRun := function()
  local ids, twists, edges, abelian, signs, checks, reductions, idx, P, B,
        aid, e, pair, cycles, balanced, varying, visit;
  ids := Concatenation(List([1,2,4,8,16,32],
    n -> List([1..NrSmallGroups(n)], i -> [n,i])));
  twists := [[2,1],[4,1],[4,2],[1,1]];
  edges := List(ids, x -> []);
  abelian := [];
  signs := []; checks := 0; reductions := 0;
  for idx in [1..Length(ids)] do
    P := SmallGroup(ids[idx]); B := AutomorphismGroup(P);
    abelian[idx] := IsAbelian(P);
    # B embeds by acting on P alone: these steps cannot stay in the box.
    if Size(P)=32 and Size(B)>32 then continue; fi;
    for aid in twists do
      e := LtwStep(P,SmallGroup(aid),B);
      checks := checks+1;
      if e.reduced then reductions := reductions+1; fi;
      if aid=[2,1] and not IsAbelian(P) and IsPGroup(B) then
        AddSet(signs,e.change);
      fi;
      e.to := Position(ids,e.target);
      if e.to <> fail then Add(edges[idx],e); fi;
    od;
  od;
  for pair in [[[64,31],[2,1]],[[64,8],[4,1]],[[64,152],[2,1]],
               [[3,1],[3,1]],[[9,1],[9,1]],[[9,2],[9,2]],[[6,1],[6,2]],
               [[12,4],[6,2]],[[27,3],[3,1]],[[8,3],[3,1]]] do
    P := SmallGroup(pair[1]);
    e := LtwStep(P,SmallGroup(pair[2]),AutomorphismGroup(P));
    checks := checks+1;
  od;
  if signs <> [-1,0,1] or reductions=0 then
    ScreenFail("missing signed C2 steps or proper central-action kernel");
  fi;

  # Enumerate simple directed cycles once, allowing a fresh twist on each edge.
  # Closed walks split into these cycles; include parallel edges and loops.
  cycles := 0; balanced := 0; varying := 0;
  visit := function(path, gain, loss, used)
    local step, j, g, l, u;
    for step in edges[Last(path)] do
      j := step.to;
      g := gain*step.moved*step.outer; l := loss*step.y;
      u := Union(used,[step.twist]);
      if j=path[1] then
        cycles := cycles+1;
        if g<>l then ScreenFail("cyclic budget"); fi;
        if l>1 then balanced := balanced+1; fi;
        if Length(path)>1 and (g=1 or ForAny(path,k -> abelian[k])) then
          ScreenFail("nonconstant cycle without gain or with abelian member");
        fi;
        if Length(path)>1 and Length(u)>1 then varying := varying+1; fi;
      elif j>path[1] and not j in path then
        visit(Concatenation(path,[j]),g,l,u);
      fi;
    od;
  end;
  for idx in [1..Length(ids)] do visit([idx],1,1,[]); od;
  if balanced=0 then ScreenFail("no cyclic test with nonunit budget"); fi;
  Print("steps=",checks," C2 signs=",signs," proper W=",reductions,
    " cycles=",cycles," nonunit budgets=",balanced,
    " nonconstant varying cycles=",varying,"\n");
end;;

LtwRun();
ScreenPass();
