Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

Lnp2Mutant := false;;

Lnp2Check := function(ok, reason)
  if not ok then ScreenFail(reason); fi;
end;;

Lnp2IsDirect := function(p, pi)
  local n, s;
  n := Kernel(pi);
  for s in ComplementClassesRepresentatives(p,n) do
    if ForAll(Elements(s), x -> ForAll(Elements(n), y -> Comm(x,y)=One(p))) then
      return true;
    fi;
  od;
  return false;
end;;

Lnp2TQ := function(p, q, pi, audit)
  local a, aa, d, e1, e2, x, y, z, elts, t, pt;
  a := AutomorphismGroup(p);
  if audit then
    aa := AutSucc(p);
    Lnp2Check(IsomorphismGroups(a,aa)<>fail, "AutSucc disagrees with concrete automorphism group");
  fi;
  d := DirectProduct(q,a);
  e1 := Embedding(d,1);
  e2 := Embedding(d,2);
  elts := [];
  for x in Elements(q) do
    for y in Elements(a) do
      if ForAll(GeneratorsOfGroup(p),
          z -> Image(pi,Image(y,z))=x*Image(pi,z)*x^-1) then
        Add(elts,Image(e1,x)*Image(e2,y));
      fi;
    od;
  od;
  Lnp2Check(Length(elts)>0, "empty T_Q");
  t := Group(elts);
  pt := RestrictedMapping(Projection(d,1),t);
  Lnp2Check(Image(pt)=q, "T_Q projection not onto");
  return [t,pt];
end;;

Lnp2Periodic := function(q, k, levels, audit)
  local p0, pi0, p, pi, i, step, k0, ki;
  p0 := DirectProduct(q,k);
  pi0 := Projection(p0,1);
  p := p0;
  pi := pi0;
  k0 := Kernel(pi0);
  Lnp2Check(Lnp2IsDirect(p0,pi0), "periodic start not direct");
  for i in [1..levels] do
    step := Lnp2TQ(p,q,pi,audit and i=1);
    p := step[1];
    pi := step[2];
    if Lnp2Mutant then
      if Lnp2IsDirect(p,pi) then
        ScreenFail("mutant swapped periodic conclusion says direct cover must be nondirect");
      fi;
    else
      Lnp2Check(Lnp2IsDirect(p,pi), "periodic orbit acquired a nondirect cover");
    fi;
  od;
  ki := Kernel(pi);
  Lnp2Check(IsomorphismGroups(p0,p)<>fail, "finite period did not return group isomorphism type");
  Lnp2Check(IsomorphismGroups(k0,ki)<>fail, "finite period changed the direct kernel");
  return true;
end;;

Lnp2Displacement := function(g, c, b)
  local v;
  v := Set(List(Elements(b), x -> RightCoset(c,Image(g,x)*x^-1)));
  return Length(v);
end;;

Lnp2CommSize := function(t, j)
  return Length(Set(List(Elements(j), x -> Comm(t,x))));
end;;

Lnp2LocalWitness := function()
  local p, q, z, ns, n, h, iso, pi, s, d, c, f, j, good, a, g, e, x,
        t, rj, rn, kc;
  q := SmallGroup(8,3);
  p := SmallGroup(64,226);
  z := Center(p);
  for n in Filtered(NormalSubgroups(p), u -> Index(p,u)=Size(q)) do
    h := NaturalHomomorphismByNormalSubgroup(p,n);
    iso := IsomorphismGroups(Image(h),q);
    if iso=fail then continue; fi;
    pi := CompositionMapping(iso,h);
    for s in ComplementClassesRepresentatives(p,n) do
      d := DerivedSubgroup(s);
      if not IsSubset(z,d) then continue; fi;
      c := Center(n);
      if not IsSubset(z,c) then continue; fi;
      f := Centralizer(n,s);
      if Size(f)=Size(n) then continue; fi;
      for j in NormalSubgroups(n) do
        if not IsSubset(f,j) then continue; fi;
        good := ForAll(Elements(n), y ->
          y in f or not IsSubset(j,
            Group(List(Elements(f),v->Comm(y,v)))));
        if not good then continue; fi;
        a := AutomorphismGroup(p);
        for g in Elements(a) do
          if not ForAll(GeneratorsOfGroup(p),
              x -> Image(pi,Image(g,x))=Image(pi,x)) then continue; fi;
          for e in [g,Inverse(g)] do
            for x in Elements(s) do
              t := Image(e,x)*x^-1;
              if t in f then continue; fi;
              rj := Lnp2Displacement(e,c,j);
              rn := Lnp2Displacement(e,c,n);
              kc := Lnp2CommSize(t,j);
              if kc<=rj and rj<rn then
                return rec(c:=c,f:=f,j:=j,n:=n,t:=t,
                           kc:=kc,rj:=rj,rn:=rn);
              fi;
            od;
          od;
        od;
      od;
    od;
  od;
  return fail;
end;;

# The one-step T_Q-fixed identity covers include both nonabelian 2-groups and
# an odd-prime class-two pair.
for q in [
    SmallGroup(8,3), SmallGroup(8,4),
    SmallGroup(27,3), SmallGroup(27,4)
  ] do
  Lnp2Check(NilpotencyClassOfGroup(q)<=2, "base lost class-two hypothesis");
  Lnp2Periodic(q,TrivialSubgroup(q),1,true);
od;

# A genuine four-level periodic cover with nontrivial kernel at p=2.
Lnp2Periodic(CyclicGroup(4),CyclicGroup(2),4,true);

# Independently evaluate every quantity in the local displacement estimate on
# a class-two cover in which the structural F/J hypotheses and strict
# r_J(g)<r_N(g) are non-vacuous.
w := Lnp2LocalWitness();;
Lnp2Check(w<>fail, "no local displacement witness found");
Lnp2Check(w.kc<=w.rj, "local commutator set exceeds r_J");
Lnp2Check(w.rj<w.rn, "local strict displacement increase failed");
Lnp2Check(Center(w.n)=w.c, "local C is not Z(N)");

ScreenPass();
