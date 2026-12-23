Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

Ltw2Check := function(ok, label, tag)
  if not ok then ScreenFail(Concatenation(label, " at ", String(tag))); fi;
end;;

Ltw2Power2 := n -> n = 2^LogInt(n,2);;

# Model B faithfully on the full underlying set, not on Z alone.
Ltw2Base := function(p)
  local pts, aut, b, z, inn, nat, q, fixed, y, lift, inc, inter, tag;
  tag := IdGroup(p);
  pts := AsList(p);
  aut := AutomorphismGroup(p);
  b := Image(ActionHomomorphism(aut,pts,OnPoints));
  Ltw2Check(Size(b)=Size(aut),"unfaithful action",tag);
  z := Center(p);
  inn := Group(List(GeneratorsOfGroup(p),x->Permutation(x,pts,OnPoints)),());
  Ltw2Check(IsSubgroup(b,inn) and Size(inn)=Index(p,z),"inner action",tag);
  nat := NaturalHomomorphismByNormalSubgroup(p,z);
  q := Image(nat);
  fixed := Filtered(AsList(Center(q)),c->ForAll(GeneratorsOfGroup(aut),
      a->Image(nat,PreImagesRepresentative(nat,c)^a)=c));
  y := Subgroup(q,fixed);
  inter := Intersection(Center(b),inn);
  lift := List(fixed,c->Permutation(PreImagesRepresentative(nat,c),pts,OnPoints));
  Ltw2Check(Size(y)=Length(fixed) and Group(lift)=inter,"Y image",tag);
  inc := GroupHomomorphismByImages(y,inter,fixed,lift);
  Ltw2Check(inc<>fail and IsBijective(inc),"Y isomorphism",tag);
  if Ltw2Power2(Size(p)) and Ltw2Power2(Size(b)) and not IsAbelian(p) then
    Ltw2Check(Size(y)>=2,"nonabelian Y bound",tag);
  fi;
  return rec(p:=p,pts:=pts,b:=b,z:=z,inn:=inn,y:=Size(y),tag:=tag);
end;;

Ltw2W := function(d,a)
  local torsion;
  torsion := Filtered(AsList(d.z),x->x^Exponent(a)=One(d.p));
  return Stabilizer(Center(d.b),List(torsion,x->Position(d.pts,x)),OnTuples);
end;;

# Hom is enumerated as possible images of independent cyclic generators.
# On P disjoint union Hom, B acts on both blocks, and Hom translates the
# second block. This constructs F without using the proposed center formula.
Ltw2Edge := function(d,a)
  local tag, pts, n, blocks, maps, post, trans, lifted, translations, fixed,
        w, f, m, mb, wc, predicted, factor, outer, ratio, joint, b, invs;
  invs := AbelianInvariants(a);
  tag := [d.tag,invs];
  pts := d.pts;
  n := Length(pts);
  b := d.b;
  blocks := List(invs,r->Filtered(AsList(d.z),x->x^r=One(d.p)));
  maps := Cartesian(blocks);
  post := function(t,g)
    return List(t,x->pts[Position(pts,x)^g]);
  end;
  trans := function(t)
    return PermList(Concatenation([1..n],List(maps,u->
      n+Position(maps,List([1..Length(t)],j->u[j]*t[j])))));
  end;
  lifted := function(g)
    return PermList(Concatenation(List([1..n],j->j^g),
        List(maps,t->n+Position(maps,post(t,g)))));
  end;
  translations := List(maps,trans);
  m := Group(translations);
  f := Group(Concatenation(translations,List(GeneratorsOfGroup(b),lifted)));
  Ltw2Check(Size(m)=Length(maps) and Size(f)=Size(b)*Size(m),"model order",tag);
  fixed := Filtered(maps,t->ForAll(GeneratorsOfGroup(b),g->post(t,g)=t));
  mb := Group(List(fixed,trans));
  w := Ltw2W(d,a);
  wc := Group(List(GeneratorsOfGroup(w),lifted),());
  Ltw2Check(Intersection(w,d.inn)=Intersection(Center(b),d.inn),"W intersection",tag);
  Ltw2Check(wc=Centralizer(Group(List(GeneratorsOfGroup(Center(b)),lifted),()),m),
            "W on Hom",tag);
  predicted := ClosureGroup(mb,wc);
  Ltw2Check(Center(f)=predicted and Size(predicted)=Size(mb)*Size(wc),
            "semidirect center",tag);
  joint := ClosureGroup(d.inn,w);
  outer := Index(b,joint);
  factor := Index(m,mb);
  ratio := Index(f,Center(f))/Index(d.p,d.z);
  Ltw2Check(ratio=factor*outer/d.y,"inner ratio", [tag,ratio,factor,outer,d.y]);
  return rec(f:=f,ratio:=ratio,factor:=factor,outer:=outer,w:=w);
end;;

# Check the additive identity by multiplying exact integers, without logs.
Ltw2Cycle := function(p,twists)
  local first, a, d, edge, lhs, rhs, nonab, alltwo, distinct, count;
  first := IdGroup(p);
  lhs := 1; rhs := 1; nonab := 0; alltwo := true; distinct := false;
  count := Length(twists);
  for a in twists do
    d := Ltw2Base(p);
    edge := Ltw2Edge(d,a);
    lhs := lhs*d.y;
    rhs := rhs*edge.factor*edge.outer;
    if not IsAbelian(p) then nonab := nonab+1; fi;
    if d.tag<>first then distinct := true; fi;
    if not Ltw2Power2(Size(p)) then alltwo := false; fi;
    if Ltw2Power2(Size(edge.f)) then
      Ltw2Check(Ltw2Power2(Size(d.b)),"cycle automorphism order",d.tag);
    fi;
    p := CallFuncList(SmallGroup,IdGroup(edge.f));
  od;
  Ltw2Check(IdGroup(p)=first,"control cycle not closed",first);
  Ltw2Check(lhs=rhs,"telescoping product",first);
  if alltwo then
    Ltw2Check(rhs>=2^nonab and (not distinct or nonab=count)
              and (nonab=0 or rhs>1),"cycle lower bound",first);
  fi;
end;;

Ltw2Run := function()
  local p, a, d, n, twists, small, id, edge, pairs, w, num, test;
  small := [CyclicGroup(2),AbelianGroup([2,2])];
  twists := Concatenation(small,[CyclicGroup(3),CyclicGroup(4),
                                 AbelianGroup([2,4]),CyclicGroup(6)]);
  num := 0;
  for n in [1..16] do
    for p in AllSmallGroups(n) do
      d := Ltw2Base(p);
      for a in twists do
        edge := Ltw2Edge(d,a);
        num := num+1;
        if d.tag=[16,8] and Size(a)=2 then
          Ltw2Check(edge.ratio=1/2,"16,8 drift",d.tag);
        fi;
      od;
    od;
  od;
  Print("Small edges checked: ",num,"\n");
  Ltw2Cycle(CyclicGroup(2),[CyclicGroup(2),CyclicGroup(6)]);
  Ltw2Cycle(SmallGroup(8,3),[CyclicGroup(3),CyclicGroup(5)]);
  Ltw2Cycle(SmallGroup(6,1),twists);
  Ltw2Cycle(DirectProduct(SmallGroup(6,1),CyclicGroup(2)),[CyclicGroup(3)]);
  # The bounded pair count uses the two A choices specified in (4).
  pairs := [];
  for n in [1,2,4,8,16,32,64] do
    for p in AllSmallGroups(n) do
      if Exponent(Center(p))<=2 or not Ltw2Power2(Size(AutomorphismGroup(p))) then
        continue;
      fi;
      d := Ltw2Base(p);
      for a in small do
        w := Ltw2W(d,a);
        if Exponent(w)=Exponent(d.z) then
          edge := Ltw2Edge(d,a);
          Add(pairs,[d.tag,IdGroup(a)]);
          Ltw2Check(edge.ratio=2,"bounded drift",Last(pairs));
        fi;
      od;
    od;
  od;
  Print("Qualifying pairs: ",pairs,"\n");
  Ltw2Check(Length(pairs)=4,"bounded pair count",pairs);
  for id in [62,70] do
    d := Ltw2Base(SmallGroup(128,id));
    for a in small do
      edge := Ltw2Edge(d,a);
      test := [d.tag,IdGroup(a),edge.ratio];
      Print("Large witness: ",test,"\n");
      Ltw2Check(Exponent(d.z)>Exponent(a) and Exponent(edge.w)=Exponent(d.z)
          and Ltw2Power2(Size(d.b)),"witness hypotheses",test);
      Ltw2Check(edge.ratio=1/2,"128 drift",test);
    od;
  od;
end;;

Ltw2Run();;
ScreenPass();
