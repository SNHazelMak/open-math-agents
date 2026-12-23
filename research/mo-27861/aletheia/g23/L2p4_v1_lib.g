# Verifier v1: independent test of a_p(Aut P) >= a_p(P) for nonabelian p-groups.
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
SetPrintFormattingStatus("*stdout*",false);;

# exact elementary p-rank by centralizer recursion; stops once 'target' reached
V1Rank := function(G,p,target)
  local recf;
  recf := function(H,b)
    local z,upper,cl,x;
    if IsAbelian(H) then
      return Maximum(b,LogInt(Size(Omega(H,p,1)),p));
    fi;
    z := Centre(H);
    b := Maximum(b,LogInt(Size(Omega(z,p,1)),p));
    upper := LogInt(Size(H),p)-1;
    if b>=upper or b>=target then return b; fi;
    for cl in ConjugacyClasses(H) do
      x := Representative(cl);
      if Order(x)=p and not x in z then
        b := recf(Centralizer(H,x),b);
        if b>=upper or b>=target then return b; fi;
      fi;
    od;
    return b;
  end;
  return recf(G,0);
end;

# random greedy maximal elementary abelian subgroups; returns best rank found
V1Greedy := function(Q,p,target,tries)
  local best,t,E,C,nf,y,o;
  best := 0;
  for t in [1..tries] do
    E := Omega(Centre(Q),p,1); nf := 0;
    while nf<40 do
      C := Centralizer(Q,E);
      y := Random(C); o := Order(y);
      if o>1 then y := y^(o/p); fi;
      if o>1 and not y in E then
        E := ClosureGroup(E,y); nf := 0;
      else nf := nf+1; fi;
    od;
    if not IsElementaryAbelian(E) then ScreenFail("greedy not elementary"); fi;
    best := Maximum(best,LogInt(Size(E),p));
    if best>=target then return best; fi;
  od;
  return best;
end;

V1Stats := [0,0,0,0];;  # tested, greedy-certified, exact-certified, equality(a(Aut)=a) found exactly
V1One := function(n,i)
  local P,p,a,A,Q,lb,ex;
  P := SmallGroup(n,i);
  if IsAbelian(P) then return; fi;
  p := PrimePGroup(P);
  a := V1Rank(P,p,infinity);
  A := AutSucc(P);
  Q := SylowSubgroup(A,p);
  V1Stats[1] := V1Stats[1]+1;
  lb := V1Greedy(Q,p,a,6);
  if lb>=a then V1Stats[2] := V1Stats[2]+1; return; fi;
  ex := V1Rank(Q,p,a);
  if ex<a then Print("COUNTEREXAMPLE ",[n,i]," a(P)=",a," a(Aut)=",ex,"\n"); ScreenFail("counterexample"); fi;
  V1Stats[3] := V1Stats[3]+1;
end;;

# sanity: exact rank vs brute force lattice on small groups
V1Sanity := function()
  local n,i,G,p,bf;
  for n in [16,32,27,81] do
    for i in [1..NrSmallGroups(n)] do
      G := SmallGroup(n,i); p := PrimePGroup(G);
      bf := Maximum(List(Filtered(List(ConjugacyClassesSubgroups(G),Representative),IsElementaryAbelian),H->LogInt(Size(H),p)));
      if bf<>V1Rank(G,p,infinity) then ScreenFail(Concatenation("rank sanity ",String([n,i]))); fi;
    od;
  od;
  Print("rank sanity OK\n");
end;;

