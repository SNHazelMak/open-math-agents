Lpc4Root := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia";
Read(Concatenation(Lpc4Root, "/screenlib.g"));
ScreenSelfTest();

Lpc4RankData := function(G)
  local p, Phi, Z, S, W, Ms, d, r, s, a, ts;
  p := PrimePGroup(G);
  Phi := FrattiniSubgroup(G);
  Z := Centre(G);
  S := Omega(Z, p, 1);
  W := ClosureGroup(S, Phi);
  d := LogInt(Index(G, Phi), p);
  r := LogInt(Size(S), p);
  s := LogInt(Index(W, Phi), p);
  Ms := List(ConjugacyClassesSubgroups(
    LatticeByCyclicExtension(G, IsElementaryAbelian)), Representative);
  a := Maximum(List(Ms, Size));
  Ms := Filtered(Ms, M -> Size(M) = a);
  a := LogInt(a, p);
  ts := List(Ms, M -> LogInt(Index(ClosureGroup(M, Phi), Phi), p));
  return rec(d := d, r := r, s := s, a := a, tmax := Maximum(ts),
    tmin := Minimum(ts), drop := ForAll(ts, t -> t <= s)
      and a > (d-s)*r, cl := NilpotencyClassOfGroup(G));
end;

Lpc4FastRankData := function(G)
  local p, Phi, Z, S, W, d, r, s, a, aW, Ms, ts;
  p := PrimePGroup(G);
  Phi := FrattiniSubgroup(G);
  Z := Centre(G);
  S := Omega(Z, p, 1);
  W := ClosureGroup(S, Phi);
  d := LogInt(Index(G, Phi), p);
  r := LogInt(Size(S), p);
  s := LogInt(Index(W, Phi), p);
  a := RankPGroup(G);
  aW := RankPGroup(W);
  if a <= (d-s)*r then
    return rec(d:=d,r:=r,s:=s,a:=a,aW:=aW,drop:=false);
  fi;
  if a > aW then
    return rec(d:=d,r:=r,s:=s,a:=a,aW:=aW,drop:=false);
  fi;
  Ms := List(ConjugacyClassesSubgroups(
    LatticeByCyclicExtension(G, IsElementaryAbelian)), Representative);
  Ms := Filtered(Ms, M -> Size(M)=p^a);
  ts := List(Ms, M -> LogInt(Index(ClosureGroup(M,Phi),Phi),p));
  return rec(d:=d,r:=r,s:=s,a:=a,aW:=aW,tmin:=Minimum(ts),
    tmax:=Maximum(ts),drop:=ForAll(ts,t->t<=s));
end;

Lpc4ElemRankData := function(G,W)
  local p,S,invs,level,nxt,E,x,E1,a,allInW;
  p:=PrimePGroup(G);
  S:=Omega(Centre(G),p,1);
  invs:=Filtered(Elements(G),x->not IsOne(x) and IsOne(x^p));
  level:=[S];
  a:=LogInt(Size(S),p);
  repeat
    nxt:=[];
    for E in level do
      for x in invs do
        if not x in E and ForAll(GeneratorsOfGroup(E),y->y^x=y) then
          E1:=ClosureGroup(E,[x]);
          if Size(E1)=p*Size(E) and not ForAny(nxt,F->Size(F)=Size(E1)
             and IsSubgroup(F,E1) and IsSubgroup(E1,F)) then Add(nxt,E1); fi;
        fi;
      od;
    od;
    if Length(nxt)=0 then
      allInW:=ForAll(level,E->IsSubgroup(W,E));
      return rec(a:=a,allInW:=allInW);
    fi;
    level:=nxt;
    a:=a+1;
  until false;
end;

Lpc4ElemIds := function(n,ids)
  local i,G,R,Phi,Z,S,W,d,r,s,Edat,AG,pg,A,aA;
  Print("ELEM ",[n,Length(ids)],"\n");
  for i in ids do
    G:=SmallGroup(n,i); Phi:=FrattiniSubgroup(G); Z:=Centre(G);
    S:=Omega(Z,2,1); W:=ClosureGroup(S,Phi);
    d:=LogInt(Index(G,Phi),2); r:=LogInt(Size(S),2);
    s:=LogInt(Index(W,Phi),2);
    Edat:=Lpc4ElemRankData(G,W);
    if Edat.allInW and Edat.a>(d-s)*r then
      AG:=AutomorphismGroup(G); pg:=IsPGroup(AG) and Size(AG)=2^LogInt(Size(AG),2);
      if pg then
        A:=Image(IsomorphismPcGroup(AG)); aA:=Lpc4ElemRankData(A,A).a;
        Print("DROP ",[n,i]," d=",d," r=",r," s=",s," a=",Edat.a,
          " cl=",NilpotencyClassOfGroup(G)," |Aut|=",Size(AG)," aAut=",aA,"\n");
      fi;
    fi;
  od;
  Print("ELEM DONE ",[n,Length(ids)],"\n");
end;

Lpc4RankExact := function(G)
  local p, Ms;
  if Size(G) = 1 then return 0; fi;
  p := PrimePGroup(G);
  Ms := List(ConjugacyClassesSubgroups(
    LatticeByCyclicExtension(G, IsElementaryAbelian)), Representative);
  return LogInt(Maximum(List(Ms, Size)), p);
end;

Lpc4Scan := function(n, lo, hi)
  local i, G, R, AG, A, aA, pg, steps, j, X, AX;
  Print("SCAN ", [n,lo,hi], "\n");
  for i in [lo..hi] do
    G := SmallGroup(n, i);
    R := Lpc4RankData(G);
    if R.drop then
      AG := AutomorphismGroup(G);
      pg := IsPGroup(AG) and Size(AG) = PrimePGroup(G)^LogInt(Size(AG), PrimePGroup(G));
      if pg then
        A := Image(IsomorphismPcGroup(AG));
        aA := Lpc4RankExact(A);
        Print("DROP ", [n,i], " d=", R.d, " r=", R.r, " s=", R.s,
          " a=", R.a, " tmin=", R.tmin, " tmax=", R.tmax,
          " cl=", R.cl, " |Aut|=", Size(AG), " aAut=", aA, "\n");
        if aA <= R.a then
          steps := [[n,i,Size(G),R.a]];
          X := A;
          for j in [2..3] do
            if not IsPGroup(X) then break; fi;
            AX := AutSucc(X);
            Add(steps, [Size(X), SafeId(X), Size(AX), Lpc4RankExact(AX)]);
            if not IsPGroup(AX) then break; fi;
            X := AX;
          od;
          Print("NONINCREASE ", steps, "\n");
        fi;
      fi;
    fi;
  od;
  Print("SCAN DONE ", [n,lo,hi], "\n");
end;

Lpc4FastIds := function(n, ids)
  local i,G,R,AG,pg,A,aA;
  Print("FAST ",[n,Length(ids)],"\n");
  for i in ids do
    G:=SmallGroup(n,i);
    R:=Lpc4FastRankData(G);
    if R.drop then
      AG:=AutomorphismGroup(G);
      pg:=Size(AG)=PrimePGroup(G)^LogInt(Size(AG),PrimePGroup(G));
      if pg then
        A:=Image(IsomorphismPcGroup(AG));
        aA:=Lpc4RankExact(A);
        Print("DROP ",[n,i]," d=",R.d," r=",R.r," s=",R.s," a=",R.a,
          " aW=",R.aW," tmin=",R.tmin," tmax=",R.tmax,
          " cl=",NilpotencyClassOfGroup(G)," |Aut|=",Size(AG),
          " aAut=",aA,"\n");
      fi;
    fi;
  od;
  Print("FAST DONE ",[n,Length(ids)],"\n");
end;

Lpc4ScanAllAutP := function(p, maxk)
  local k, n, i, G, AG, R, A, aA, nG, pg, j, X, AX, chain;
  for k in [1..maxk] do
    n := p^k;
    nG := 0;
    for i in [1..NrSmallGroups(n)] do
      G := SmallGroup(n, i);
      AG := AutomorphismGroup(G);
      pg := Size(AG) = p^LogInt(Size(AG), p);
      if pg then
        nG := nG + 1;
        R := Lpc4RankData(G);
        A := Image(IsomorphismPcGroup(AG));
        aA := Lpc4RankExact(A);
        Print("AUTP ", [n,i], " d=", R.d, " r=", R.r, " s=", R.s,
          " a=", R.a, " tmin=", R.tmin, " tmax=", R.tmax, " drop=",
          R.drop, " cl=", R.cl, " |Aut|=", Size(AG), " aAut=", aA, "\n");
        if aA <= R.a then
          chain := [[n,i,Size(G),R.a],[Size(A),SafeId(A),aA]];
          X := A;
          for j in [2..3] do
            if Size(X) = 1 then break; fi;
            AX := AutSucc(X);
            Add(chain, [Size(AX),SafeId(AX),Lpc4RankExact(AX)]);
            X := AX;
          od;
          Print("NONINCREASE ", chain, "\n");
        fi;
      fi;
    od;
    Print("AUTP TOTAL ", [n,nG], "\n");
  od;
end;
