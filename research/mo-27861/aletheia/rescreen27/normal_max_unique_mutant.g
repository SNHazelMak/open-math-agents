Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

NMGuard := function(s,p) return s >= p; end;;
NMClock := function() return QuoInt(NanosecondsSinceEpoch(),10^6); end;;

# Every maximum of H contains Omega_1(Z(H)). If larger, it is a
# maximum in C_H(x) for some order-p x outside this central subgroup.
# Multiplying x by any element of the subgroup changes neither test.
# For Aut(P) stop as soon as a witness of strictly larger rank is found.
NMMax := function(G,p,limit,deadline)
  local seen,best,maxima,walk;
  seen := []; best := 0; maxima := [];
  walk := function(H)
    local T,x;
    if NMClock() >= deadline or H in seen then return; fi;
    Add(seen,H);
    T := Omega(Centre(H),p);
    if Size(T) > best then best := Size(T); maxima := []; fi;
    if Size(T) = best and limit = infinity then AddSet(maxima,T); fi;
    if best > limit or IsAbelian(H) then return; fi;
    for x in RightTransversal(H,T) do
      if NMClock() >= deadline or best > limit then return; fi;
      if not x in T and IsOne(x^p) then walk(Centralizer(H,x)); fi;
    od;
  end;
  walk(G);
  if NMClock() >= deadline then return fail; fi;
  return rec(size:=best, maxima:=maxima);
end;;

NMCase := function(p,n,i,deadline,c)
  local G,S,A,D,U,V,normal,eligible,edge,H,M;
  G := SmallGroup(n,i);
  if IsAbelian(G) then return true; fi;
  S := Omega(Centre(G),p);
  if not IsSubgroup(FrattiniSubgroup(G),S) then return true; fi;
  c.frat := c.frat+1;
  if NMClock() >= deadline then return false; fi;
  A := AutomorphismGroup(G);
  if NMClock() >= deadline then return false; fi;
  if not IsPGroup(A) or Size(A) mod p <> 0 then return true; fi;
  c.paut := c.paut+1;
  D := Image(IsomorphismPcGroup(A));
  if NMClock() >= deadline then return false; fi;
  U := NMMax(G,p,infinity,deadline);
  if U = fail then return false; fi;
  normal := Filtered(U.maxima,M -> IsNormal(G,M));
  eligible := Filtered(normal,M -> NMGuard(Size(S),p) or
                                  Size(Centralizer(G,M)) > U.size);
  if NMClock() >= deadline then return false; fi;
  # Weakening: omit only the elementary rank equality.
  if Length(eligible)>0 then
    c.weak := c.weak+1;
    c.weakPairs := c.weakPairs+Length(eligible)*Length(normal);
    if Length(normal)>1 then c.weakBad := c.weakBad+1; fi;
  fi;
  V := NMMax(D,p,U.size,deadline);
  if V = fail then return false; fi;
  edge := V.size = U.size;
  if not edge then return true; fi;
  c.edge := c.edge+1;
  if Length(normal)>1 then c.multi := c.multi+1; fi;
  if Length(eligible)>0 then
    c.full := c.full+1;
    c.pairs := c.pairs+Length(eligible)*Length(normal);
    for M in eligible do
      if ForAny(normal,H -> H <> M) then
        ScreenFail(Concatenation("distinct normal maxima: SmallGroup",
          String([n,i])," |S|=",String(Size(S))," |M|=",String(U.size),
          " |C(M)|=",String(Size(Centralizer(G,M)))," #normal=",
          String(Length(normal))," |Aut|=",String(Size(D))));
      fi;
    od;
  fi;
  # The second automorphism group is diagnostic only, not a hypothesis.
  if NMClock() >= deadline then return false; fi;
  H := AutomorphismGroup(D);
  if NMClock() >= deadline then return false; fi;
  c.towers := c.towers+1;
  if IsPGroup(H) then c.pTowers := c.pTowers+1; fi;
  return true;
end;;

NMRun := function()
  local start,total,fields,pe,p,n,i,k,c,stop,deadline,count;
  start := NMClock();
  total := rec(scanned:=0, skipped:=0, frat:=0, paut:=0, weak:=0,
    weakPairs:=0, weakBad:=0, edge:=0, multi:=0, full:=0, pairs:=0,
    towers:=0, pTowers:=0);
  fields := RecNames(total);
  for pe in [[2,3],[2,4],[2,5],[2,6],[3,3],[3,4],[3,5],[5,3],[5,4],[2,7],[3,6]] do
    p := pe[1]; n := p^pe[2]; count := NumberSmallGroups(n);
    c := rec(); for k in fields do c.(k) := 0; od;
    stop := start+760000;
    if n = 128 then stop := start+460000; fi;
    Print("Order ",n," (",count,")\n");
    for i in [1..count] do
      if NMClock() >= stop then
        c.skipped := c.skipped+count-i+1;
        break;
      fi;
      deadline := Minimum(stop,NMClock()+2500);
      if NMCase(p,n,i,deadline,c) and NMClock()<deadline then
        c.scanned := c.scanned+1;
      else c.skipped := c.skipped+1; fi;
    od;
    for k in fields do total.(k) := total.(k)+c.(k); od;
    Print("Order ",n," ",c," elapsed ms=",NMClock()-start,"\n");
  od;
  Print("TOTAL ",total,"\n");
  if total.full=0 then Print("vacuous: zero full-hypothesis instances\n"); fi;
  ScreenPass();
end;;
NMRun();
