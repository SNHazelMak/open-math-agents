Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# Recover every maximum of P. For a successor, stop at any witness
# above a(P): one larger elementary subgroup disproves equality.
NDBCmaxima := function(g,p,limit,deadline)
  local best,seen,visit;
  best := [];
  seen := [];
  visit := function(c)
    local z,s,x,result;
    if NanosecondsSinceEpoch() >= deadline then return fail; fi;
    if c in seen then return false; fi;
    AddSet(seen,c);
    z := Center(c);
    s := Omega(z,p);
    if best = [] or Size(s) > Size(best[1]) then
      best := [s];
    elif Size(s) = Size(best[1]) then
      AddSet(best,s);
    fi;
    if Size(s) >= limit then return true; fi;
    # Every maximum in c contains s. If larger, it includes a
    # nontrivial coset x*s of order-p elements and lies in C_c(x).
    for x in RightTransversal(c,s) do
      if NanosecondsSinceEpoch() >= deadline then return fail; fi;
      if x <> One(c) and x^p = One(c) and not x in z then
        result := visit(Centralizer(c,x));
        if result <> false then return result; fi;
      fi;
    od;
    return false;
  end;
  if visit(g) = fail then return fail; fi;
  return best;
end;;

NDBCtest := function(g,p,deadline)
  local z,aut,a,aa,m,am,bm,size,normal,big,edge,weak,full;
  if IsAbelian(g) then return 0; fi;
  z := Center(g);
  if Size(z) <= p or Exponent(z) <> p or
     not IsSubgroup(FrattiniSubgroup(g),z) then return 0; fi;
  aut := AutomorphismGroup(g);
  if not IsPGroup(aut) or Size(aut) mod p <> 0 then return 0; fi;
  if NanosecondsSinceEpoch() >= deadline then return fail; fi;
  a := Image(IsomorphismPcGroup(aut));
  if IsAbelian(a) then return 0; fi;
  z := Center(a);
  if Exponent(z) <> p or not IsSubgroup(FrattiniSubgroup(a),z) then
    return 0;
  fi;
  m := NDBCmaxima(g,p,Size(g)+1,deadline);
  if m = fail then return fail; fi;
  size := Size(m[1]);
  normal := Filtered(m,h->IsNormal(g,h));
  big := Length(normal) = 1 and Size(Centralizer(g,normal[1])) > size;
  am := NDBCmaxima(a,p,p*size,deadline);
  if am = fail then return fail; fi;
  edge := Size(am[1]) = size;
  # Relax the two-step Edge requirement, retaining nonabelian p-groups
  # P and Aut(P), both centre/Frattini conditions and the exact M test.
  weak := big;
  full := false;
  if edge and big then
    if NanosecondsSinceEpoch() >= deadline then return fail; fi;
    aa := AutomorphismGroup(a);
    if IsPGroup(aa) and Size(aa) mod p = 0 then
      bm := NDBCmaxima(Image(IsomorphismPcGroup(aa)),p,p*size,deadline);
      if bm = fail then return fail; fi;
      full := Size(bm[1]) = size;
    fi;
  fi;
  return rec(edge:=edge,weak:=weak,full:=full,na:=Size(a),
             rank:=LogInt(size,p),rankCap:=LogInt(Size(am[1]),p));
end;;

NDBCscan := function()
  local start,stop,n,p,i,deadline,r,weak,full,edge,oneEdge,skipped,total,
        bad,first,wrong,id,weakBad;
  start := NanosecondsSinceEpoch();
  stop := start + 760*10^9;
  total := 0; weak := 0; full := 0; skipped := 0; edge := 0;
  bad := 0; weakBad := 0; oneEdge := 0; first := "";
  for n in [8,16,32,64,128,27,81,243,729,125,625] do
    p := SmallestRootInt(n);
    for i in [1..NrSmallGroups(n)] do
      total := total+1;
      deadline := Minimum(stop,NanosecondsSinceEpoch()+2*10^9);
      if NanosecondsSinceEpoch() >= stop then
        skipped := skipped+1; continue;
      fi;
      r := NDBCtest(SmallGroup(n,i),p,deadline);
      if r = fail or NanosecondsSinceEpoch() >= deadline then
        skipped := skipped+1; continue;
      fi;
      if r = 0 then continue; fi;
      if r.edge then edge := edge+1; fi;
      if not r.weak then continue; fi;
      weak := weak+1;
      if r.edge then oneEdge := oneEdge+1; fi;
      if n > r.na then weakBad := weakBad+1; fi;
      if r.full then full := full+1; fi;
      id := Concatenation("SmallGroup(",String(n),",",String(i),
          ") |Aut|=",String(r.na)," a(P)=",String(r.rank),
          " Aut rank witness=",String(r.rankCap)," full=",String(r.full));
      if weak <= 3 or r.full then Print(id,"\n"); fi;
      # False variant on the weakened cohort: p |P| + 1 <= |Aut(P)|.
      wrong := r.weak and p*n+1 > r.na;
      if wrong then
        bad := bad+1;
        if first = "" or r.full then first := id; fi;
      fi;
    od;
    Print("order ",n," cumulative: seen=",total," skipped=",skipped,
          " Edge(P) after centre filters=",edge," weakened=",weak,
          " full=",full," failures=",bad," seconds=",
          QuoInt(NanosecondsSinceEpoch()-start,10^9),"\n");
  od;
  Print("Drop Edge(Aut P) only: ",oneEdge,
        "; relax both edges: ",weak," (original bound violated: ",weakBad,")\n");
  if full = 0 then Print("Full hypotheses: vacuous\n"); fi;
  if weak = 0 then ScreenFail("No weakened controls"); fi;
  if bad > 0 then ScreenFail(first); fi;
  ScreenPass();
end;;
NDBCscan();
