Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# Exhibit an internal direct product, avoiding a large blind isomorphism search.
C5Decomposition := function(S,q)
  local Z, inv, u, v, D, z, H, w;
  Z := Center(S);
  inv := Filtered(AsList(S), g -> Order(g)=2 and not g in Z);
  for u in inv do
    v := First(inv, g -> Order(u*g)=4);
    if v <> fail then
      D := Group(u,v);
      if Size(D)<>8 or IdGroup(D)<>[8,3] then return false; fi;
      z := First(AsList(Z), g -> Order(g)=q and Size(Group(u,v,g))=8*q);
      if z <> fail then
        H := Group(u,v,z);
        w := First(AsList(Z), g -> Order(g)=2 and not g in H);
        if w <> fail and Group(u,v,z,w)=S then return true; fi;
      fi;
    fi;
  od;
  return false;
end;;

C5Run := function()
  local c, t, total, count, b, a, q, A, U, iso, B, roots, orbits,
        split, x, y, alpha, target, model, orb, P, aut, S, second, label;
  c := CyclicGroup(2);
  t := GeneratorsOfGroup(c)[1];
  total := 0;
  count := 0;
  for b in [1..3] do
    for a in [8-b..11-b] do
      label := Concatenation(" at (",String(a),",",String(b),")");
      q := 2^(a-2);
      A := AbelianGroup(IsPcGroup,[2^a,2^b]);
      U := AutomorphismGroup(A);
      iso := IsomorphismPcGroup(U);
      B := Image(iso);
      roots := Filtered(AsList(B), g -> g^2=One(B));
      orbits := OrbitsDomain(B,roots,OnPoints);
      if Set(Concatenation(orbits))<>Set(roots) then
        ScreenFail(Concatenation("incomplete conjugation orbits",label));
      fi;
      total := total+Length(roots);
      count := count+Length(orbits);
      split := f -> SemidirectProduct(c,GroupHomomorphismByImages(c,U,[t],[f]),A);
      target := fail;
      if b=1 then
        x := GeneratorsOfGroup(A)[1];
        y := GeneratorsOfGroup(A)[2];
        alpha := GroupHomomorphismByImages(A,A,[x,y],[x^(1+q)*y,x^(2*q)*y]);
        if alpha=fail or not alpha in U or Order(alpha)<>2 then
          ScreenFail(Concatenation("presentation action",label));
        fi;
        target := Image(iso,alpha);
        if not target in roots then ScreenFail("missing model action"); fi;
        model := split(alpha);
      fi;
      for orb in orbits do
        if target in orb then
          P := model;
        else
          P := split(PreImagesRepresentative(iso,orb[1]));
        fi;
        if Size(P)<>2*Size(A) then ScreenFail("incorrect split product order"); fi;
        aut := AutomorphismGroup(P);
        if Size(aut)=Size(P) then
          if b<>1 or not IsPGroup(aut) then
            ScreenFail(Concatenation("unexpected equal-order automorphism group",label));
          fi;
          if not target in orb and IsomorphismGroups(P,model)=fail then
            ScreenFail(Concatenation("additional isomorphism class",label));
          fi;
          S := AutSucc(P);
          if Size(S)<>Size(P) or not C5Decomposition(S,q) then
            ScreenFail(Concatenation("automorphism direct product",label));
          fi;
          if Exponent(S)=Exponent(P) and IsomorphismGroups(S,P)<>fail then
            ScreenFail(Concatenation("self-isomorphic",label));
          fi;
          second := Size(AutSucc(S));
          if second<>1024*q or second<>64*Size(P) then
            ScreenFail(Concatenation("second automorphism order",label));
          fi;
        elif target in orb then
          ScreenFail(Concatenation("model missed equal order",label));
        fi;
      od;
      Print("Checked",label,": ",Length(roots)," actions, ",Length(orbits)," orbits\n");
    od;
  od;
  if total<>1728 then ScreenFail(Concatenation("actions: ",String(total))); fi;
  if count<>230 then ScreenFail(Concatenation("orbits: ",String(count))); fi;
  ScreenPass();
end;;
C5Run();
