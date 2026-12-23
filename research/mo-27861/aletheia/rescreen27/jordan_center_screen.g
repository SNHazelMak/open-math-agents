Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

JCMutant := false;;
JCNow := function() return IO_gettimeofday().tv_sec; end;;

# Every maximum contains the elementary centre. Extend one coset at a
# time; the last nonempty layer contains all maxima, not just normal ones.
JCMaxima := function(g,z,p,deadline)
  local layer,next,seen,h,x,k,key;
  layer := [z];
  repeat
    next := []; seen := [];
    for h in layer do
      if JCNow() >= deadline then return fail; fi;
      for x in RightTransversal(Centralizer(g,h),h) do
        if x <> One(g) and x^p = One(g) then
          k := ClosureGroup(h,x);
          key := AsSet(k);
          if not key in seen then Add(seen,key); Add(next,k); fi;
        fi;
      od;
    od;
    if IsEmpty(next) then return layer; fi;
    layer := next;
  until false;
end;;

# Return the maximum EA order, stopping with a strict witness if > bound.
# A noncentral order-p element of a maximum forces it into a proper
# centralizer. Conjugacy representatives suffice when computing just rank.
JCRankOrder := function(g,p,bound,deadline)
  local z,best,x,c,v,seen,try;
  if JCNow() >= deadline then return fail; fi;
  z := Center(g);
  best := Number(Elements(z),x -> x^p = One(g));
  if best > bound or z = g then return best; fi;
  seen := [];
  try := function(x)
    local h,b;
    if JCNow() >= deadline then return fail; fi;
    if x in z or x^p <> One(g) then return best; fi;
    h := Centralizer(g,x);
    if Size(h) <= best or ForAny(seen,k -> IsSubgroup(k,h)) then return best; fi;
    Add(seen,h);
    b := JCRankOrder(h,p,bound,deadline);
    if b = fail then return fail; fi;
    return Maximum(best,b);
  end;
  for x in Reversed(AsList(Pcgs(g))) do
    best := try(x);
    if best = fail or best > bound then return best; fi;
  od;
  for c in ConjugacyClasses(g) do
    best := try(Representative(c));
    if best = fail or best > bound then return best; fi;
  od;
  return best;
end;;

JCCheck := function(n,i,p,deadline)
  local g,z,aut,a,y,layer,m,r,ra,b,rb,weak,edge,edge2;
  g := SmallGroup(n,i);
  if IsAbelian(g) then return false; fi;
  z := Center(g);
  if Size(z) <= p or Exponent(z) <> p or
     not IsSubgroup(FrattiniSubgroup(g),z) then return false; fi;
  aut := AutomorphismGroup(g);
  if JCNow() >= deadline then return fail; fi;
  if SmallestRootInt(Size(aut)) <> p then return false; fi;
  layer := JCMaxima(g,z,p,deadline);
  if layer = fail then return fail; fi;
  r := Size(layer[1]);
  m := Filtered(layer,h -> IsNormal(g,h));
  if Length(m) <> 1 or Size(Centralizer(g,m[1])) <= r then return false; fi;
  a := Image(IsomorphismPcGroup(aut));
  if JCNow() >= deadline then return fail; fi;
  y := Center(a);
  if Exponent(y) <> p or not IsSubgroup(FrattiniSubgroup(a),y) then return false; fi;
  ra := JCRankOrder(a,p,r,deadline);
  if ra = fail then return fail; fi;
  edge := ra = r;
  edge2 := false;
  if edge and not IsAbelian(a) then
    b := AutomorphismGroup(a);
    if JCNow() >= deadline then return fail; fi;
    if SmallestRootInt(Size(b)) = p then
      rb := JCRankOrder(Image(IsomorphismPcGroup(b)),p,r,deadline);
      if rb = fail then return fail; fi;
      edge2 := rb = r;
    fi;
  fi;
  return rec(id:=[n,i],p:=p,z:=Size(z),a:=Size(a),y:=Size(y),
             rank:=LogInt(r,p),autRankLower:=LogInt(ra,p),
             edge:=edge,noSize:=edge and edge2,full:=edge and edge2 and Size(a)=n);
end;;

JCRun := function()
  local start,n,p,i,total,skipped,weak,edge,noSize,full,hits,found,d,t,res;
  start := JCNow();
  total := 0; skipped := 0; weak := 0; edge := 0; noSize := 0; full := 0;
  hits := 0; found := fail;
  for n in [8,16,32,64,27,81,243,125,625,128,729] do
    p := SmallestRootInt(n);
    Print("Starting order ",n,"\n");
    for i in [1..NumberSmallGroups(n)] do
      total := total+1;
      d := Minimum(start+810,JCNow()+5);
      if JCNow() >= d then skipped := skipped+1; continue; fi;
      res := JCCheck(n,i,p,d);
      if res = fail or JCNow() >= d then skipped := skipped+1; continue; fi;
      if res = false then continue; fi;
      weak := weak+1;
      if res.edge then edge := edge+1; fi;
      if res.noSize then noSize := noSize+1; fi;
      if res.full then full := full+1; fi;
      if res.y > p then hits := hits+1; fi;
      if (JCMutant or res.full) and res.y <= p and found = fail then found := res; fi;
    od;
    Print("Through ",n," scanned=",total," skipped=",skipped," weak=",weak,
          " weakWithEdge=",edge," dropSizeOnly=",noSize," full=",full,
          " seconds=",JCNow()-start,"\n");
  od;
  Print("Weak = retain both centre/Frattini tests, nonabelian P, p-group Aut,",
        " large Z(P), unique normal maximum and strict centralizer;",
        " omit order and tower rank/second-edge constraints. Weak hits=",hits,
        " misses=",weak-hits,"\n");
  if full = 0 then Print("Full hypotheses vacuous among completed groups.\n"); fi;
  if found <> fail then ScreenFail(Concatenation("small automorphism centre ",String(found))); fi;
  ScreenPass();
end;;
JCRun();
