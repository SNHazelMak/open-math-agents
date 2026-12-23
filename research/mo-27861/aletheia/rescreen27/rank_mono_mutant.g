Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# Exact p-rank. E is elementary abelian, L a union of E-cosets of
# elements of order dividing p centralizing E. Seek E <= M contained
# in L. For x outside E, either M contains <E,x>, or M avoids all
# its elements outside E. In the first branch retain only whole
# <E,x>-cosets: any partial coset cannot meet M.
RMNow := function() return QuoInt(NanosecondsSinceEpoch(),1000000); end;;
RMRank := function(G,p,deadline)
  local best,visit,one,L;
  if IsAbelian(G) then return Length(AbelianInvariants(G)); fi;
  one := One(G);
  L := Set(Filtered(AsList(G),x->x^p=one));
  best := 1;
  visit := function(E,L)
    local x,F,y,T,powers,whole;
    best := Maximum(best,Length(E));
    while Length(L) >= p*best do
      if RMNow() >= deadline then return fail; fi;
      x := First(L,y->not y in E);
      powers := List([1..p-1],i->x^i);
      F := Union(E,Concatenation(List(powers,z->List(E,y->z*y))));
      T := [];
      for y in L do
        if x*y=y*x then
          if p=2 then whole := x*y in L;
          else whole := ForAll(powers,z->z*y in L); fi;
          if whole then Add(T,y); fi;
        fi;
      od;
      if Length(T) >= p*best and visit(F,T)=fail then return fail; fi;
      L := Difference(L,Difference(F,E));
    od;
    return true;
  end;
  if visit([one],L)=fail or RMNow() >= deadline then return fail; fi;
  return LogInt(best,p);
end;;

RMScan := function()
  local total,weakTotal,edges,skips,t0,p,n,budget,limit,i,G,A,H,
        full,weak,skip,abel,other,t,a,b,eligible,orders,order,count,strict;
  t0 := RMNow();
  total := 0; weakTotal := 0; edges := 0; skips := 0; strict := 0;
  orders := [[2,8,3],[2,16,4],[2,32,10],[2,64,70],[2,128,385],
             [3,27,4],[3,81,5],[3,243,17],[3,729,110],[5,125,4],[5,625,6]];
  budget := t0;
  for order in orders do
    p := order[1]; n := order[2]; budget := budget+1000*order[3];
    full := 0; weak := 0; skip := 0; abel := 0; other := 0;
    count := NrSmallGroups(n);
    Print("Scanning order ",n," (",count,")\n");
    for i in [1..count] do
      t := RMNow();
      if t >= budget then skip := skip+count-i+1; break; fi;
      limit := Minimum(t+1500,budget);
      G := SmallGroup(n,i);
      # There are no centre or Frattini hypotheses in rank_mono.
      if IsAbelian(G) then abel := abel+1; continue; fi;
      A := AutomorphismGroup(G);
      eligible := IsPGroup(A) and Size(A) mod p=0;
      # Sample up to four additional non-p automorphism groups per
      # order. Every elementary abelian p-subgroup lies in a Sylow.
      if not eligible and weak>=4 then other := other+1; continue; fi;
      if RMNow() >= limit or Size(A)>8192 then skip := skip+1; continue; fi;
      if IsSolvableGroup(A) then H := Image(IsomorphismPcGroup(A));
      else H := Image(IsomorphismPermGroup(A)); fi;
      if Size(H)<>Size(A) then ScreenFail("automorphism conversion"); fi;
      if not eligible then H := SylowSubgroup(H,p); fi;
      if RMNow() >= limit then skip := skip+1; continue; fi;
      a := RMRank(G,p,limit);
      if a=fail then skip := skip+1; continue; fi;
      b := RMRank(H,p,limit);
      if b=fail or RMNow()>=limit then skip := skip+1; continue; fi;
      if eligible then
        full := full+1;
        if a=b then edges := edges+1; fi;
        if a<b then strict := strict+1; fi;
        if a+1>b then
          Print("Order ",n," full=",full," weakened-only=",weak," skipped=",skip,"\n");
          ScreenFail(Concatenation("SmallGroup",String([n,i])," ranks ",
                     String([a,b])," |Aut|=",String(Size(A))));
        fi;
      else
        weak := weak+1;
        if a>b then Print("Weakened only: ",[n,i]," ranks ",[a,b],"\n"); fi;
      fi;
    od;
    total := total+full; weakTotal := weakTotal+weak; skips := skips+skip;
    Print(n,": full=",full," weakened-only=",weak," skipped=",skip,
          " abelian=",abel," non-p not sampled=",other," elapsed ms=",RMNow()-t0,"\n");
    if full=0 then Print("Order ",n,": vacuous full hypothesis\n"); fi;
  od;
  Print("Full=",total," equality=",edges," strict=",strict,
        " weakened (drop Aut p-group)=",total+weakTotal,
        " additional=",weakTotal," skipped=",skips,"\n");
  if total=0 then ScreenFail("vacuous full hypothesis"); fi;
  ScreenPass();
end;;
RMScan();
