Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

Lnc3Expected := 33;;

# Recover the relative group inside the actual automorphism group: first
# stabilize the kernel, then take the kernel of the permutation action on Q.
Lnc3Relative := function(G, Q, U)
  local T, s, pi, stab, action;
  T := Image(Embedding(G,2));
  s := Embedding(G,1);
  pi := Projection(G);
  stab := Stabilizer(U,T,function(t,u) return Image(u,t); end);
  action := ActionHomomorphism(stab,Elements(Q),function(x,u)
    return Image(pi,Image(u,Image(s,x)));
  end);
  return Size(Kernel(action));
end;;

# Can conjugations on the chosen section be extended fixing the kernel
# pointwise? Ask GAP to check the proposed generator images against relations.
Lnc3Lifts := function(G)
  local v, q;
  v := GeneratorsOfGroup(Image(Embedding(G,2)));
  q := GeneratorsOfGroup(Image(Embedding(G,1)));
  return ForAll(q,x->GroupHomomorphismByImages(G,G,Concatenation(v,q),
    Concatenation(v,List(q,y->y^x))) <> fail);
end;;

Lnc3Split := function(p, k)
  local V, B, H, gens, twists, reps, Q, f, r, rho, G, U, rel, ratio, n,
        high, sd, least, control, label;
  V := SmallGroup(p^3,k);
  B := AutomorphismGroup(V);
  H := SylowSubgroup(B,p);
  gens := SmallGeneratingSet(H);
  # GQuotients identifies maps modulo Aut(H). Restore every twist, then
  # identify only changes of kernel coordinates normalizing the image.
  twists := List(Elements(AutomorphismGroup(H)),a->List(gens,h->Image(a,h)));
  reps := List(Orbits(Normalizer(B,H),twists,OnTuples),
               o->GroupHomomorphismByImages(H,H,gens,o[1]));
  n := 0; high := 0; sd := []; least := infinity;
  for Q in AllSmallGroups(p^4) do
    if IsAbelian(Q) then continue; fi;
    for f in GQuotients(Q,H) do
      if n = 0 then
        control := GQuotients(Q,Center(H))[1];
        if not Lnc3Lifts(SemidirectProduct(Q,control,V)) then
          ScreenFail("abelian-image section control failed");
        fi;
      fi;
      for r in reps do
        rho := f*r;
        if not IsSurjective(rho) or IsTrivial(Image(rho,DerivedSubgroup(Q))) then
          ScreenFail("degenerate action");
        fi;
        G := SemidirectProduct(Q,rho,V);
        label := Concatenation(" Q=",String(IdGroup(Q))," V=",String(IdGroup(V)));
        if Lnc3Lifts(G) then ScreenFail(Concatenation("section lifts",label)); fi;
        U := AutomorphismGroup(G);
        rel := Lnc3Relative(G,Q,U);
        ratio := p^PValuation(rel,p)/Size(V);
        least := Minimum(least,ratio);
        n := n+1;
        if NilpotencyClassOfGroup(Q) >= 3 then
          high := high+1;
          if Size(U) <= Size(G) then ScreenFail(Concatenation("no growth",label)); fi;
          if Size(G) = 128 then
            if IdGroup(Q) = [16,8] then AddSet(sd,IdGroup(G)); fi;
            if rel <> Lnc3Expected then
              ScreenFail(Concatenation("relative order ",String(rel)," instead of ",
                String(Lnc3Expected),label," G=",String(IdGroup(G))));
            fi;
          fi;
        fi;
      od;
    od;
  od;
  Print("V=",IdGroup(V)," split=",n," class>=3=",high," SD=",sd,
        " minimum relative p-part / |V|=",least,"\n");
  if high = 0 or least <> p^2 then ScreenFail("split sample minimum"); fi;
  if p = 2 and (high <> 6 or Length(sd) <> 2) then
    ScreenFail("missing order-128 classes or semidihedral outcome");
  fi;
  return n;
end;;

# Independent SmallGroups sample, without assuming any splitting. These
# indices were selected by screening normal elementary abelian subgroups.
Lnc3Covers := function()
  local i, G, V, n, nonsplit, found;
  n := 0; nonsplit := 0;
  for i in [71,72,73,74,75,76,83,84,327,328,333,334,339,340,345,346,
            922,923,970,971] do
    G := SmallGroup(128,i);
    found := false;
    for V in NormalSubgroups(G) do
      if Size(V)=8 and IsElementaryAbelian(V) and
         not IsTrivial(CommutatorSubgroup(DerivedSubgroup(G),V)) and
         NilpotencyClassOfGroup(G/V)>=3 then
        found := true;
        n := n+1;
        if IsEmpty(ComplementClassesRepresentatives(G,V)) then
          nonsplit := nonsplit+1;
        fi;
      fi;
    od;
    if not found then ScreenFail("cover sample missed its hypotheses"); fi;
    if Size(AutSucc(G)) <= Size(G) then
      ScreenFail(Concatenation("no growth for ",String(IdGroup(G))));
    fi;
  od;
  Print("SmallGroups covers=",n," nonsplit=",nonsplit,"\n");
  if nonsplit = 0 then ScreenFail("no nonsplit cover tested"); fi;
end;;

Lnc3Split(2,5);;
Lnc3Split(2,2);;
Lnc3Covers();
if Lnc3Split(3,5)+Lnc3Split(3,2) <> 288 then ScreenFail("ternary sample count"); fi;
ScreenPass();
