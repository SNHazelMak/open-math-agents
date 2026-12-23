Read("../screenlib.g");;
ScreenSelfTest();
SetPrintFormattingStatus("*stdout*",false);;
Reset(GlobalMersenneTwister,24123);;

# Return exact rank or stop early with a certified lower bound >= target.
Rank5:=function(G,p,target)
  local best,visit;
  best:=0;
  visit:=function(C)
    local S,seen,cl,D,cc;
    if Size(C)<=p^best or best>=target then return; fi;
    S:=Omega(Centre(C),p,1);
    best:=Maximum(best,LogInt(Size(S),p));
    if IsAbelian(C) or Size(C)<p^(best+2) or best>=target then return; fi;
    seen:=[];
    cc:=Filtered(ConjugacyClasses(C),c->Size(c)>1 and Order(Representative(c))=p);
    SortBy(cc,Size);
    for cl in cc do
      if Size(C)<=p^best*Size(cl) or best>=target then break; fi;
      D:=Centralizer(C,Representative(cl));
      if not ForAny(seen,H->IsSubgroup(H,D)) then
        Add(seen,D);
        visit(D);
      fi;
    od;
  end;
  visit(G);
  return best;
end;;

Greedy5:=function(G,p,target,tries)
  local i,E,x,C,n;
  for i in [1..tries] do
    C:=G;
    E:=Omega(Centre(G),p,1);
    n:=0;
    while n<18 and Size(E)<p^target do
      x:=Random(C);
      if not IsOne(x) then x:=x^(Order(x)/p); fi;
      if not x in E then
        E:=ClosureGroup(E,x);
        C:=Centralizer(C,x);
        n:=0;
      else
        n:=n+1;
      fi;
    od;
    if not IsElementaryAbelian(E) then ScreenFail("witness"); fi;
    if Size(E)>=p^target then return true; fi;
  od;
  return false;
end;;

Data5:=function(G,a)
  return [Size(G),a,NilpotencyClassOfGroup(G),Size(Centre(G)),RankPGroup(G)];
end;;

Inspect5:=function(G,p,id)
  local n,d,Z,r,F,S,Q,b,a,A,Y,c,v;
  n:=LogInt(Size(G),p);
  d:=RankPGroup(G);
  if 2*d>n+1 then return 1; fi;
  if NilpotencyClassOfGroup(G)<3 then return 2; fi;
  Z:=Centre(G);
  r:=RankPGroup(Z);
  if (r+1)*d>n+1 then return 3; fi;
  F:=FrattiniSubgroup(G);
  S:=Omega(Z,p,1);
  if not IsSubgroup(F,S) then return 4; fi;
  Q:=G/Z;
  b:=RankPGroup(Centre(Q));
  if b<(d-1)*r then return 5; fi;
  # a(P) <= a(Phi)+1 in the equality locus.
  v:=Rank5(F,p,infinity)+1;
  if d*r>v or Rank5(Q,p,v-d*r+b+1)>v-d*r+b then return 6; fi;
  a:=Rank5(G,p,v+1);
  if a>v or a<d*r or Rank5(Q,p,a-d*r+b+1)>a-d*r+b then return 7; fi;
  A:=AutomorphismGroup(G);
  if p^LogInt(Size(A),p)<>Size(A) then return 8; fi;
  Y:=Image(IsomorphismPcGroup(A));
  if Greedy5(Y,p,a+1,5) then return 9; fi;
  Print("EXACT ",id," ",Data5(G,a)," |A|=",Size(Y),"\n");
  c:=Rank5(Y,p,a+1);
  if c>a then return 10; fi;
  if c<a then ScreenFail("drop"); fi;
  Print("EQ ",id," ",Data5(G,a)," ",Data5(Y,c),"\n");
  return 11;
end;;

Scan5:=function(n,ids)
  local cnt,i,j,t,p;
  p:=SmallestRootInt(n);
  cnt:=List([1..11],x->0);
  t:=Runtime();
  Print("BEGIN ",n," ",[ids[1],Last(ids),Length(ids)],"\n");
  for i in ids do
    j:=Inspect5(SmallGroup(n,i),p,[n,i]); cnt[j]:=cnt[j]+1;
    if Sum(cnt) mod 500=0 then Print("AT ",[n,i]," ",cnt," ms=",Runtime()-t,"\n"); fi;
  od;
  Print("END ",n," ",cnt," ms=",Runtime()-t,"\n");
end;;
