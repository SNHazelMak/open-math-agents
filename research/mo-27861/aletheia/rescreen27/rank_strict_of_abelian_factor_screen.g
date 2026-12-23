Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

requiredGap := 1;;
nowMS := function() return QuoInt(NanosecondsSinceEpoch(),1000000); end;;

HasAbelianSummand := function(G,p)
  local Z,elts,S,k,K,x;
  Z := Centre(G);
  if Size(Z) = p then return false; fi;
  elts := Elements(Z);
  S := Subgroup(G,Filtered(elts,z->z^p=One(G)));
  if not IsSubgroup(FrattiniSubgroup(G),S) then return true; fi;
  # A central x of order k=p^i splits iff its image in G/(G' G^k)
  # still has order k: in that abelian quotient some cyclic coordinate
  # maps x to a generator of order k, giving a retraction onto <x>.
  k := p^2;
  while k <= Exponent(Z) do
    K := ClosureGroup(DerivedSubgroup(G),List(GeneratorsOfGroup(G),g->g^k));
    for x in elts do
      if Order(x)=k and not x^(k/p) in K then return true; fi;
    od;
    k := k*p;
  od;
  return false;
end;;

# Every elementary abelian subgroup has an echelon basis on the prime
# order pc series: one normalized leading entry per occupied layer, zero
# at all other pivots. Search from the deepest pivot upwards. Commuting
# order-p rows of distinct depths conversely generate the indicated rank.
ExactRank := function(G,p,deadline)
  local pc,rows,x,i,best,visit,count,expired;
  pc := Pcgs(G);
  if not ForAll(RelativeOrders(pc),r->r=p) then ScreenFail("pc series"); fi;
  rows := List(pc,g->[]);
  count := 0;
  for x in G do
    count := count+1;
    if count mod 256=0 and nowMS()>deadline then return fail; fi;
    if x<>One(G) and x^p=One(G) then
      i := DepthOfPcElement(pc,x);
      if p=2 or ExponentOfPcElement(pc,x,i)=1 then Add(rows[i],x); fi;
    fi;
  od;
  best := 0;
  expired := false;
  visit := function(layers,d)
    local j,y,smaller,k,choices;
    best := Maximum(best,d);
    while Length(layers)+d>best do
      j := Remove(layers);
      for y in j[2] do
        if nowMS()>deadline then expired := true; return; fi;
        smaller := [];
        for k in layers do
          choices := Filtered(k[2],z->ExponentOfPcElement(pc,z,j[1])=0
                                    and Comm(z,y)=One(G));
          if Length(choices)>0 then Add(smaller,[k[1],choices]); fi;
        od;
        visit(smaller,d+1);
        if expired or best=Length(layers)+d+1 then return; fi;
      od;
    od;
  end;
  visit(List(Filtered([1..Length(pc)],k->Length(rows[k])>0),k->[k,rows[k]]),0);
  if expired or nowMS()>deadline then return fail; fi;
  return best;
end;;

RunOrder := function(n,p,stop)
  local i,G,A,a,b,t,N,weak,full,done,skipped,gaps;
  N := NumberSmallGroups(n);
  weak := 0; full := 0; done := 0; skipped := 0; gaps := [];
  Print("order ",n," starting: ",N," groups\n");
  for i in [1..N] do
    if nowMS()>=stop then skipped := skipped+N-i+1; break; fi;
    t := Minimum(stop,nowMS()+1600);
    G := SmallGroup(n,i);
    if IsAbelian(G) or not HasAbelianSummand(G,p) then continue; fi;
    weak := weak+1;
    if nowMS()>t then skipped := skipped+1; continue; fi;
    A := AutomorphismGroup(G);
    if nowMS()>t then skipped := skipped+1; continue; fi;
    if Size(A)<>p^LogInt(Size(A),p) then continue; fi;
    full := full+1;
    A := Image(IsomorphismPcGroup(A));
    if nowMS()>t then skipped := skipped+1; continue; fi;
    a := ExactRank(G,p,t);
    if a=fail then skipped := skipped+1; continue; fi;
    b := ExactRank(A,p,t);
    if b=fail then skipped := skipped+1; continue; fi;
    done := done+1;
    Add(gaps,b-a);
    if b-a<requiredGap then
      ScreenFail(Concatenation("SmallGroup ",String([n,i])," ranks ",
                 String([a,b])," required gap ",String(requiredGap)));
    fi;
  od;
  Print("order ",n,": weakened (omit Aut p-group)=",weak,", full=",full,
        ", tested=",done,", skipped=",skipped,", gaps=",Collected(gaps),"\n");
  if full=0 then Print("order ",n,": vacuous (no verified instances)\n"); fi;
  return [weak,full,done,skipped];
end;;

startMS := nowMS();;
totals := [0,0,0,0];;
for pair in [[8,2],[16,2],[32,2],[64,2],[27,3],[81,3],[243,3],[729,3],
             [125,5],[625,5],[128,2]] do
  totals := totals+RunOrder(pair[1],pair[2],startMS+745000);
od;
Print("Totals [weakened,full,tested,skipped]=",totals,
      ", elapsed ms=",nowMS()-startMS,"\n");
if totals[3]=0 then ScreenFail("vacuous: no full instances tested"); fi;
ScreenPass();
