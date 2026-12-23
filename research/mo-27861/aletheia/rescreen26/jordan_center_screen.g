Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

JCS_IsElementaryAbelian := function(G, p)
  return IsTrivial(G) or
    (IsAbelian(G) and ForAll(Elements(G), x -> x^p = One(G)));
end;

JCS_OMEGA := function(G, p)
  local gens;
  gens := Filtered(Elements(Center(G)), x -> x^p = One(G));
  return Subgroup(G, gens);
end;

JCS_StructuralP := function(P, p)
  local Z, S, Phi;
  Z := Center(P);
  if not JCS_IsElementaryAbelian(JCS_OMEGA(P,p),p) then
    ScreenFail("internal omega is not elementary abelian");
  fi;
  if not JCS_IsElementaryAbelian(Z,p) or Size(Z) <= p then
    return false;
  fi;
  S := JCS_OMEGA(P,p);
  Phi := FrattiniSubgroup(P);
  return ForAll(Elements(S), x -> x in Phi);
end;

JCS_EAMaxima := function(G, p)
  local e, candidates, level, next, nextKeys, H, x, K, key,
        rank, maxima, normal;
  e := Elements(G);
  candidates := Filtered(e, x -> x <> One(G) and x^p = One(G));
  level := [TrivialSubgroup(G)];
  rank := 0;
  while true do
    next := [];
    nextKeys := [];
    for H in level do
      for x in candidates do
        if not x in H and ForAll(Elements(H), h -> h*x = x*h) then
          K := ClosureGroup(H,x);
          if Size(K) = p*Size(H) then
            key := String(SortedList(List(Elements(K), y -> PositionSorted(e,y))));
            if not key in nextKeys then
              Add(next,K);
              Add(nextKeys,key);
            fi;
          fi;
        fi;
      od;
    od;
    if Length(next)=0 then
      maxima := level;
      break;
    fi;
    level := next;
    rank := rank+1;
  od;
  normal := Filtered(maxima, H -> IsNormal(G,H));
  return rec(rank:=rank, maxima:=maxima, normalMaxima:=normal);
end;

JCS_IdCheck := function(G, label)
  local id, twin, iso;
  id := SafeId(G);
  if id=fail then
    ScreenFail(Concatenation(label," has no IdGroup"));
  fi;
  twin := SmallGroup(id[1],id[2]);
  iso := IsomorphismGroups(G,twin);
  if iso=fail then
    ScreenFail(Concatenation(label," IdGroup isomorphism check"));
  fi;
  return id;
end;

JCS_Check := function()
  local p,n,ord,P,Apair,A,Pdata,Adata,idP,idA,norm,
        goodCentral, B, Bdata, weakCount, fullCount, weakBad,
        fullBad, examined, groups, gnum, S, Z;
  weakCount := 0;
  fullCount := 0;
  weakBad := 0;
  fullBad := 0;
  examined := 0;
  for p in [2,3] do
    for n in [1..7] do
      if p=3 and n>6 then continue; fi;
      ord := p^n;
      groups := AllSmallGroups(ord);
      gnum := 0;
      for P in groups do
        gnum := gnum+1;
        examined := examined+1;
        if RemInt(examined,100)=0 then
          Print("JORDAN PROGRESS ",p,"^",n," examined=",examined,
                " weak=",weakCount," full=",fullCount,"\n");
        fi;

        if IsAbelian(P) or not JCS_StructuralP(P,p) then
          continue;
        fi;

        Pdata := JCS_EAMaxima(P,p);
        norm := Pdata.normalMaxima;
        if Length(norm)=0 then
          continue;
        fi;
        goodCentral := Filtered(norm,
          M -> IsSubgroup(Centralizer(P,M),M) and Centralizer(P,M) <> M);
        if Length(goodCentral)=0 then
          continue;
        fi;

        A := AutSucc(P);
        if Size(A) <> Size(P) or not IsPGroup(A) then
          continue;
        fi;
        idP := JCS_IdCheck(P, "P");
        idA := JCS_IdCheck(A, "Aut(P)");
        Adata := JCS_EAMaxima(A,p);
        if Adata.rank <> Pdata.rank then
          continue;
        fi;

        weakCount := weakCount+1;
        Z := Center(A);
        if Size(Z) <= p then
          weakBad := weakBad+1;
        fi;

        if Length(norm)<>1 or not norm[1] in goodCentral then
          continue;
        fi;
        if IsAbelian(A) or not JCS_IsElementaryAbelian(Center(A),p) then
          continue;
        fi;
        S := JCS_OMEGA(A,p);
        if not ForAll(Elements(S), x -> x in FrattiniSubgroup(A)) then
          continue;
        fi;

        B := AutSucc(A);
        if not IsPGroup(B) then
          continue;
        fi;
        Bdata := JCS_EAMaxima(B,p);
        if Bdata.rank <> Adata.rank then
          continue;
        fi;

        fullCount := fullCount+1;
        if Size(Z) <= p then
          fullBad := fullBad+1;
          Print("JORDAN FULL FAILURE P=",idP," A=",idA,"\n");
        else
          Print("JORDAN INSTANCE P=",idP," A=",idA,
                " |Z(A)|=",Size(Z)," a=",Adata.rank,
                " normalMax=",Length(norm),"\n");
        fi;
      od;
      Print("JORDAN ORDER DONE ",ord," count=",gnum,
            " weak=",weakCount," full=",fullCount,"\n");
    od;
  od;
  Print("JORDAN COUNTS examined=",examined,
        " full=",fullCount," weakened=",weakCount,
        " fullConclusionFailures=",fullBad,
        " weakenedConclusionFailures=",weakBad,"\n");
  if fullCount=0 then
    ScreenFail("NO FULL HYPOTHESIS INSTANCES");
  elif fullBad>0 then
    ScreenFail("CLAIM CONCLUSION FAILED");
  fi;
  Print("JORDAN SCREEN DETAILS conclusion checked on every full instance; ",
        "weakened count drops Edge(A), S(A), Z(A), and uniqueness\n");
  ScreenPass();
end;

JCS_Check();
