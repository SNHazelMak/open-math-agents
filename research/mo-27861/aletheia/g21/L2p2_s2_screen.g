Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

L2p2Screen := function()
  local n, i, p, a, b, c, z, d, e, E, id, bad, cl, next, start, path,
        small, h, om, gens, elts, maps, alpha, beta, vals, f, disp, k, ak,
        count, higher, drops, checked, moving, witnesses, cycles, rank, j;
  count := 0; higher := []; drops := 0; checked := 0;
  moving := 0; witnesses := 0; cycles := 0;
  next := []; small := [];
  bad := reason -> ScreenFail(Concatenation(String(id), ": ", reason));
  for n in [1,2,4,8,16,32,64,128] do
    next[n] := [];
    for i in [1..NumberSmallGroups(n)] do
      id := [n,i];
      p := SmallGroup(n,i);
      a := AutomorphismGroup(p);
      if not IsPGroup(a) or (Size(a)>1 and Size(a) mod 2<>0) then continue; fi;
      b := AutSucc(p);
      if Size(b)<=128 then next[n][i] := IdGroup(b); fi;
      cl := NilpotencyClassOfGroup(p);
      z := Center(p); E := Exponent(z);
      if cl>2 and NilpotencyClassOfGroup(b)<cl and
          Exponent(Center(b))=E then
        drops := drops+1;
      fi;
      if cl<>2 then continue; fi;
      Add(small,id);
      count := count+1;
      c := Center(a);
      d := DerivedSubgroup(p); e := Exponent(d);
      if Exponent(p/z)<>e then bad("quotient and derived exponents differ"); fi;
      if E>=4 and Exponent(c)=E then Add(higher,id); fi;
      gens := GeneratorsOfGroup(p); elts := Elements(p);
      h := Subgroup(p,Union(GeneratorsOfGroup(d),Set(elts,x->x^e)));
      om := Filtered(Elements(z),x->x^e=One(p));
      # For large centers test generators: under composition the new
      # displacement is f(x)*alpha(g(x)), and z and h are characteristic.
      maps := GeneratorsOfGroup(c);
      if n<=64 or Size(c)<=16 or e>=4 then maps := Elements(c); fi;
      for alpha in maps do
        checked := checked+1;
        disp := x -> x^-1*Image(alpha,x);
        vals := List(gens,disp);
        if not ForAll(vals,x->x in z and x in h) then
          bad("displacement outside center or power-derived subgroup");
        fi;
        f := GroupHomomorphismByImages(p,z,gens,vals);
        # Once generator displacements are central, x -> x*f(x) is
        # a homomorphism agreeing with alpha on a generating set.
        if f=fail or ((n<=64 or e>=4) and
           not ForAll(elts,x->Image(f,x)=disp(x))) then
          bad("displacement is not a central homomorphism");
        fi;
        if not ForAll(Union(Elements(d),om),x->disp(x)=One(p)) then
          bad("derived or Omega subgroup moved");
        fi;
        for beta in GeneratorsOfGroup(a) do
          if not ForAll(gens,x->disp(Image(beta,x))=Image(beta,disp(x))) then
            bad("displacement not Aut-equivariant");
          fi;
        od;
        if not ForAll(GeneratorsOfGroup(z),x->disp(x)=One(p)) then
          moving := moving+1;
          if e=E then bad("central automorphism moves the center"); fi;
        fi;
        if e=E then
          for k in [2..E] do
            ak := alpha^k;
            if not ForAll(gens,x->x^-1*Image(ak,x)=disp(x)^k) then
              bad("power displacement mismatch");
            fi;
          od;
        fi;
      od;
      # One equal-exponent step suffices here; no assumption of a return.
      if e=E and Exponent(Center(b))=E then
        if not ForAny(Elements(c),x->Order(x)=E) or
           not ForAny(Elements(Intersection(z,h)),x->Order(x)=E) then
          bad("missing order-E witness");
        fi;
        witnesses := witnesses+1;
      fi;
    od;
    Print("through ",n,": class two ",count,", central maps ",checked,
          ", drops with unchanged center exponent ",drops,"\n");
  od;
  # Only closed walks entirely in the computed table certify periodicity.
  for start in small do
    id := start; path := [];
    while not id in path and IsBound(next[id[1]][id[2]]) do
      Add(path,id); id := next[id[1]][id[2]];
    od;
    if id<>start or Length(path)<2 then continue; fi;
    cycles := cycles+1;
    p := SmallGroup(id[1],id[2]); z := Center(p); E := Exponent(z);
    for j in path do
      if Exponent(Center(SmallGroup(j[1],j[2])))<>E then
        bad("center exponent changes along cycle");
      fi;
    od;
    if Size(z)<=4 then
      rank := RankPGroup(p);
      if z<>FrattiniSubgroup(p) or Size(z)<>4 or not IsElementaryAbelian(z)
         or Size(p)<>2^(rank+2) or rank<10 then
        bad("small-center periodic structure");
      fi;
    fi;
  od;
  Print("higher equality cases ",higher,", witness checks ",witnesses,
        ", center movers ",moving,", nonconstant returns ",cycles,"\n");
  if count<>865 or Length(higher)<>5 then ScreenFail("class-two census"); fi;
  if witnesses=0 or moving=0 then ScreenFail("missing boundary cases"); fi;
end;;
L2p2Screen();
ScreenPass();
