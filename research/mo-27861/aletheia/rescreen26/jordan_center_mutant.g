Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

JCM_IsElementaryAbelian := function(G, p)
  return IsTrivial(G) or
    (IsAbelian(G) and ForAll(Elements(G), x -> x^p = One(G)));
end;

JCM_OMEGA := function(G, p)
  return Subgroup(G, Filtered(Elements(Center(G)), x -> x^p = One(G)));
end;

JCM_StructuralP := function(P, p)
  local Z;
  Z := Center(P);
  return JCM_IsElementaryAbelian(Z,p) and Size(Z)>p and
    ForAll(Elements(JCM_OMEGA(P,p)), x -> x in FrattiniSubgroup(P));
end;

JCM_EAMaxima := function(G, p)
  local e, candidates, level, next, nextKeys, H, x, K, key, rank, normal;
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
          if Size(K)=p*Size(H) then
            key := String(SortedList(List(Elements(K), y -> PositionSorted(e,y))));
            if not key in nextKeys then
              Add(next,K);
              Add(nextKeys,key);
            fi;
          fi;
        fi;
      od;
    od;
    if Length(next)=0 then break; fi;
    level := next;
    rank := rank+1;
  od;
  normal := Filtered(level, H -> IsNormal(G,H));
  return rec(rank:=rank, normalMaxima:=normal);
end;

JCM_IdCheck := function(G)
  local id, iso;
  id := SafeId(G);
  if id=fail or IsomorphismGroups(G,SmallGroup(id[1],id[2]))=fail then
    ScreenFail("IdGroup/isomorphism check in mutant");
  fi;
  return id;
end;

JCM_Check := function()
  local p,n,ord,P,A,B,Pdata,Adata,Bdata,norm,good,full,weak,examined,
        idP,idA,mutantWitnesses;
  full := 0;
  weak := 0;
  examined := 0;
  mutantWitnesses := [];
  for p in [2,3] do
    for n in [1..7] do
      if p=3 and n>6 then continue; fi;
      ord := p^n;
      for P in AllSmallGroups(ord) do
        examined := examined+1;
        if RemInt(examined,100)=0 then
          Print("JORDAN MUTANT PROGRESS examined=",examined,
                " weak=",weak," full=",full,"\n");
        fi;
        if IsAbelian(P) or not JCM_StructuralP(P,p) then continue; fi;
        Pdata := JCM_EAMaxima(P,p);
        norm := Pdata.normalMaxima;
        if Length(norm)=0 then continue; fi;
        good := Filtered(norm,
          M -> IsSubgroup(Centralizer(P,M),M) and Centralizer(P,M)<>M);
        if Length(good)=0 then continue; fi;
        A := AutSucc(P);
        if Size(A)<>Size(P) or not IsPGroup(A) then continue; fi;
        idP := JCM_IdCheck(P);
        idA := JCM_IdCheck(A);
        Adata := JCM_EAMaxima(A,p);
        if Adata.rank<>Pdata.rank then continue; fi;
        weak := weak+1;
        if Length(norm)<>1 or not norm[1] in good then continue; fi;
        if IsAbelian(A) or not JCM_IsElementaryAbelian(Center(A),p) then
          continue;
        fi;
        if not ForAll(Elements(JCM_OMEGA(A,p)),
          x -> x in FrattiniSubgroup(A)) then continue; fi;
        B := AutSucc(A);
        if not IsPGroup(B) then continue; fi;
        Bdata := JCM_EAMaxima(B,p);
        if Bdata.rank<>Adata.rank then continue; fi;
        full := full+1;
        if Size(Center(A))<=p^2 then
          Add(mutantWitnesses,[p,idP,idA,Size(Center(A))]);
        fi;
      od;
    od;
  od;
  Print("JORDAN MUTANT COUNTS examined=",examined,
        " full=",full," weakened=",weak,
        " witnesses=",Length(mutantWitnesses),"\n");
  if full=0 then
    ScreenFail("MUTANT TEST HAD NO REAL HYPOTHESIS INSTANCES");
  elif Length(mutantWitnesses)=0 then
    ScreenFail("MUTANT WAS NOT REJECTED");
  fi;
  Print("JORDAN MUTANT REJECTED stronger conclusion |Z(Aut(P))|>p^2; ",
        "witnesses=",mutantWitnesses,"\n");
  ScreenFail("MUTANT REJECTED");
end;

JCM_Check();
