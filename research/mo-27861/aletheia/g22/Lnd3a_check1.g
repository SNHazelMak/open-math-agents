# Lnd3a check 1: twisted section, criterion (3), propagation (H)->(H), output (1),
# and the class-free local inequality (2), over class >= 3 bases.
# Explicit formulas (left conventions of the proof are realised by explicit
# products; GAP's right action only changes which element is called psi_q).
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();

Cm := function(a,b) return a*b*a^-1*b^-1; end;   # [a,b]=aba^-1b^-1

stats := rec();
Bump := function(k) if not IsBound(stats.(k)) then stats.(k):=0; fi; stats.(k):=stats.(k)+1; end;

TestCover := function(Q, N, alpha, Hflag, doLocal)
  local P, eQ, eN, s, Ns, gQ, gN, A, nat, R, psi, q, imgs, Fplus, fixDer, D, Qd, g3,
        u, ZN, ZR, J, Uset, f, ok, F, C, Js, Jcands, Jgood, movers, g, h, eps, x, t,
        rJ, rN, cnt, ts, sQ, conjs, RF, iso;
  P := SemidirectProduct(Q, alpha, N);
  eQ := Embedding(P,1); eN := Embedding(P,2);
  Ns := Image(eN); s := x -> Image(eQ,x);
  gQ := GeneratorsOfGroup(Q); gN := GeneratorsOfGroup(Ns);
  D := DerivedSubgroup(Q); g3 := CommutatorSubgroup(D,Q);
  # twisted maps psi_q : n s(x) -> n s(q^-1 x q)
  psi := [];
  for q in gQ do
    imgs := Concatenation(List(gQ, y -> s(y^q)), gN);
    f := GroupHomomorphismByImages(P, P, Concatenation(List(gQ,s), gN), imgs);
    if f = fail or not IsBijective(f) then Bump("psiFAIL"); return; fi;
    Add(psi, f);
  od;
  A := AutomorphismGroup(P);
  nat := NaturalHomomorphismByNormalSubgroup(P, Ns);
  iso := IsomorphismPermGroup(A);
  R := SubgroupProperty(Image(iso), b -> ForAll(GeneratorsOfGroup(P),
          y -> Image(nat, Image(PreImagesRepresentative(iso,b),y)) = Image(nat,y)));
  R := PreImage(iso, R);
  if Size(R) > 20000 then Bump("Rtoolarge"); return; fi;
  # (3): u commutes with all psi_q  <=>  u fixes s(Q')
  Fplus := Filtered(AsList(R), u -> ForAll(psi, f -> u*f = f*u));
  fixDer := Filtered(AsList(R), u -> ForAll(GeneratorsOfGroup(D), z -> Image(u, s(z)) = s(z)));
  if Set(Fplus) <> Set(fixDer) then Bump("crit3FAIL"); else Bump("crit3ok"); fi;
  ZN := Centre(Ns);
  # propagation: under (H) every u in R fixes s(gamma_3 Q), and Z(R) <= F^+
  if Hflag then
    if ForAll(AsList(R), u -> ForAll(GeneratorsOfGroup(g3), z -> Image(u,s(z)) = s(z)))
      then Bump("gamma3fixedOK"); else Bump("gamma3fixedFAIL"); fi;
  else
    if not ForAll(AsList(R), u -> ForAll(GeneratorsOfGroup(g3), z -> Image(u,s(z)) = s(z)))
      then Bump("nonH_gamma3moved"); else Bump("nonH_gamma3fixed"); fi;
  fi;
  ZR := Centre(R);
  if ForAll(GeneratorsOfGroup(ZR), u -> u in Fplus) then Bump("ZRinFplusOK"); else Bump("ZRinFplusFAIL"); fi;
  # output condition (1) with J+ = {c_n}, F+ ; requires Z(N)<=Z(P), i.e. Hflag
  if Hflag then
    J := Group(List(gN, n -> ConjugatorAutomorphism(P, n)), IdentityMapping(P));
    RF := TrivialSubgroup(R);
    for f in Fplus do if not f in RF then RF := ClosureGroup(RF, f); fi; od;
    RF := Group(SmallGeneratingSet(RF), IdentityMapping(P));
    if not ForAll(GeneratorsOfGroup(J), j -> j in R and j in RF) then Bump("JinFFAIL"); fi;
    Uset := Filtered(AsList(R), u -> ForAll(GeneratorsOfGroup(RF), f -> Comm(u,f) in J));
    if ForAll(Uset, u -> u in RF) then Bump("out1OK"); else Bump("out1FAIL"); fi;
    if Size(RF) = Size(R) then Bump("outputFequalsN"); fi;
  fi;
  # class-free local inequality (2) on the input itself (section s, C = N cap Z(P))
  if doLocal then
    sQ := Image(eQ);
    F := Centralizer(Ns, sQ);
    C := Intersection(Ns, Centre(P));
    if F = Ns then Bump("inputDirect"); return; fi;
    Jcands := Filtered(List(NormalSubgroups(Ns)), Jn -> IsSubset(F, Jn));
    Jgood := Filtered(Jcands, Jn -> ForAll(AsList(Ns), t -> (t in F) or
                    not ForAll(GeneratorsOfGroup(F), a -> Cm(t,a) in Jn)));
    if Length(Jgood) = 0 then Bump("noJ"); return; fi;
    movers := Filtered(AsList(R), g -> not ForAll(GeneratorsOfGroup(D), z -> Image(g,s(z)) = s(z)));
    Bump("localCovers");
    for Js in Jgood do
      rN := g -> Size(Set(List(AsList(Ns), b -> RightCoset(C, Image(g,b)*b^-1))));
      rJ := g -> Size(Set(List(AsList(Js), b -> RightCoset(C, Image(g,b)*b^-1))));
      for g in movers do
        cnt := 0;
        for eps in [1,-1] do
          h := g^eps;
          for x in AsList(Q) do
            t := Image(h, s(x)) * s(x)^-1;
            if not t in F then
              cnt := cnt + 1;
              ts := Size(Set(List(AsList(Js), j -> Cm(t,j))));
              if not (ts <= rJ(g) and rJ(g) < rN(g)) then Bump("ineq2FAIL"); fi;
            fi;
          od;
        od;
        if cnt = 0 then Bump("noActiveT_FAIL"); else Bump("ineq2checked"); fi;
      od;
    od;
  fi;
end;

RunBase := function(Q, Nlist, doLocal)
  local N, AN, homs, a, ZN, Hflag, k;
  for N in Nlist do
    AN := AutomorphismGroup(N);
    homs := AllHomomorphismClasses(Q, AN);
    k := 0;
    for a in homs do
      if not IsSubset(Kernel(a), DerivedSubgroup(Q)) then continue; fi;
      if Size(Image(a)) = 1 then continue; fi;
      ZN := Centre(N);
      Hflag := ForAll(GeneratorsOfGroup(Image(a)), b -> ForAll(GeneratorsOfGroup(ZN), z -> Image(b,z)=z));
      k := k + 1;
      TestCover(Q, N, a, Hflag, doLocal);
    od;
    Print("  Q=", IdGroup(Q), " class ", NilpotencyClassOfGroup(Q), " N=", IdGroup(N), " actions ", k, " ", stats, "\n");
  od;
end;

bases2 := [SmallGroup(16,7), SmallGroup(16,8), SmallGroup(16,9)];
Append(bases2, Filtered(AllSmallGroups(32), G -> NilpotencyClassOfGroup(G) >= 3){[1..3]});
for Q in bases2 do
  RunBase(Q, [SmallGroup(8,3), SmallGroup(8,4), SmallGroup(4,2), SmallGroup(8,2)], true);
od;
Print("p=2 DONE ", stats, "\n");
bases3 := Filtered(AllSmallGroups(81), G -> NilpotencyClassOfGroup(G) = 3){[1..2]};
for Q in bases3 do
  RunBase(Q, [SmallGroup(27,3), SmallGroup(27,4), SmallGroup(9,2)], false);
od;
Print("ALL DONE ", stats, "\n");
