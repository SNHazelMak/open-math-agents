Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

BCmutant := false;;
BCnow := function()
  local t;
  t := IO_gettimeofday();
  return 1000*t.tv_sec + QuoInt(t.tv_usec,1000);
end;;
BCstart := BCnow();;
BCdeadline := BCstart + 10000;;

BCsocle := function(G,p)
  return Filtered(AsSSortedList(Center(G)),x -> x^p=One(G));
end;;

# Every maximum contains S. Search by elementary abelian extensions.
# If the rank must match a known rank, a larger witness suffices to reject.
# At each node X consists of
# allowable order-p elements outside E centralizing E. Process a child
# only at the first of its new elements; exclude that element thereafter.
BClayers := function(G,p,S,bound)
  local best,maxima,visit,over,X,g,H,y;
  best := Length(S);
  maxima := [];
  over := false;
  if best > bound then return rec(size:=best); fi;
  if Size(G)>bound then
    H := Subgroup(G,S);
    for g in Reversed(AsList(Pcgs(G))) do
      y := g^QuoInt(Order(g),p);
      if not y in H and ForAll(GeneratorsOfGroup(H), x -> x*y=y*x) then
        H := ClosureGroup(H,y);
        if Size(H)>bound then return rec(size:=Size(H)); fi;
      fi;
    od;
  fi;
  visit := function(E,X)
    local x,T,Y,j;
    X:=ShallowCopy(X);
    if Length(E)>best then best:=Length(E); maxima:=[]; fi;
    if best>bound then return; fi;
    if Length(E)=best then Add(maxima,E); fi;
    while Length(X)+Length(E)>=Maximum(best,p*Length(E)) do
      if BCnow()>BCdeadline then over:=true; return; fi;
      x := X[Length(X)];
      T := [];
      for j in [1..p-1] do Append(T,List(E,z->z*x^j)); od;
      T := Set(T);
      if IsSubset(X,T) then
        Y := Filtered(Difference(X,T),z->z*x=x*z);
        visit(Union(E,T),Y);
        if over or best>bound then return; fi;
      fi;
      Remove(X);
    od;
  end;
  X := Difference(Filtered(AsSSortedList(G),x -> x^p=One(G)),S);
  visit(S,X);
  if over or BCnow()>BCdeadline then return fail; fi;
  return rec(size:=best,maxima:=maxima);
end;;

BCflags := function(G,p,L)
  local E,M,big,uniq,weakBig,c;
  big:=false; uniq:=true; weakBig:=false;
  for E in L.maxima do
    if BCnow()>BCdeadline then return fail; fi;
    M:=Subgroup(G,E);
    if not IsNormal(G,M) then continue; fi;
    c:=Size(Centralizer(G,M));
    if c>=Length(E) then weakBig:=true; fi;
    if c>Length(E) then
      big:=true;
      # Order-p subgroups of G/M intersect only at 1. Count their
      # union, including 1, by counting the preimages in G.
      if Number(AsList(G),x->x^p in M)<>p*Length(E) then uniq:=false; fi;
    fi;
  od;
  return [big,uniq,weakBig];
end;;

BCcontrols := function()
  local c,G,L;
  for c in [[2,8,3,4,2,[false,true,true]],[2,8,4,2,1,[true,false,true]],
            [2,4,1,2,1,[true,true,true]],[3,27,3,9,4],[5,125,3,25,6]] do
    G:=SmallGroup(c[2],c[3]);
    L:=BClayers(G,c[1],BCsocle(G,c[1]),Size(G));
    if L=fail or L.size<>c[4] or Length(L.maxima)<>c[5] then
      ScreenFail(Concatenation("rank controls ",String(c)));
    fi;
    if Length(c)=6 and BCflags(G,c[1],L)<>c[6] then
      ScreenFail(Concatenation("centralizer/uniqueness controls ",String(c)));
    fi;
  od;
  Print("rank, centralizer and uniqueness controls OK\n");
end;;
BCcontrols();

BCtest := function(n,i,p)
  local G,S,A,U,B,L,K,T,F,J;
  G:=SmallGroup(n,i);
  if IsAbelian(G) then return 1; fi;
  S:=BCsocle(G,p);
  if not ForAll(S,x->x in FrattiniSubgroup(G)) then return 2; fi;
  A:=AutomorphismGroup(G);
  if not IsPrimePowerInt(Size(A)) or Size(A) mod p<>0 then return 3; fi;
  if BCnow()>BCdeadline then return fail; fi;
  A:=Image(IsomorphismPcGroup(A));
  L:=BClayers(G,p,S,n);
  if L=fail then return fail; fi;
  U:=BCsocle(A,p);
  K:=BClayers(A,p,U,L.size);
  if K=fail then return fail; fi;
  if K.size<>L.size then return 4; fi;
  if IsAbelian(A) or not ForAll(U,x->x in FrattiniSubgroup(A)) then return 5; fi;
  F:=BCflags(G,p,L);
  J:=BCflags(A,p,K);
  if F=fail or J=fail then return fail; fi;
  B:=AutomorphismGroup(A);
  if not IsPrimePowerInt(Size(B)) or Size(B) mod p<>0 then return 6; fi;
  if BCnow()>BCdeadline then return fail; fi;
  B:=Image(IsomorphismPcGroup(B));
  T:=BClayers(B,p,BCsocle(B,p),K.size);
  if T=fail then return fail; fi;
  if T.size<>K.size then return 7; fi;
  Print("two edges ",[n,i]," sizes ",[n,Size(A),Size(B)]," rank ",
        LogInt(L.size,p)," Big/Uniq/weakBig ",F," ",J,"\n");
  if not F[2] or not J[2] then return 8; fi;
  if F[1] and J[1] then return 10; fi;
  if F[3] and J[3] then return 12; fi;
  return 9;
end;;

BCrun := function()
  local totals,counts,p,n,i,k,s,ns,witness;
  totals:=List([1..12],x->0);
  witness:=fail;
  Print("bins: abelian, not SFrat, not pAut, rank change, Aut abelian/not SFrat, ",
    "not pAut2, rank2 change, not Uniq, no Big pair or mutant, full, skipped, mutant only\n");
  for n in [8,16,32,64,27,81,243,125,625,729,128] do
    p:=FactorsInt(n)[1];
    ns:=NumberSmallGroups(n);
    counts:=List([1..12],x->0);
    Print("starting order ",n," (",ns,")\n");
    for i in [1..ns] do
      s:=BCnow();
      BCdeadline:=Minimum(s+3500,BCstart+735000);
      if s>=BCdeadline then
        counts[11]:=counts[11]+ns-i+1;
        break;
      fi;
      k:=BCtest(n,i,p);
      if k=fail or BCnow()>BCdeadline then k:=11; fi;
      counts[k]:=counts[k]+1;
      if k=12 and witness=fail then witness:=[n,i]; fi;
      if k=10 then ScreenFail(Concatenation("full witness ",String([n,i]))); fi;
    od;
    totals:=totals+counts;
    Print("order ",n,": ",counts," elapsed ms ",BCnow()-BCstart,"\n");
  od;
  Print("totals ",totals," full=",totals[10]," weakened (omit BigCent pair)=",
    totals[9]+totals[10]+totals[12]," skipped=",totals[11],
    " mutant (BigCent >=)=",totals[12]+totals[10],"\n");
  if totals[10]=0 then Print("vacuous: zero full-hypothesis instances\n"); fi;
  if BCmutant and witness<>fail then
    ScreenFail(Concatenation("BigCent >= witness ",String(witness)));
  fi;
  ScreenPass();
end;;
BCrun();
