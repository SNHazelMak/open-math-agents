Read("../screenlib.g");;
ScreenSelfTest();
SetPrintFormattingStatus("*stdout*",false);;
Reset(GlobalMersenneTwister,524);;
Rank5b:=function(G,p,target)
  local best,visit;
  best:=0;
  visit:=function(C)
    local S,cl,x,D,seen,cc;
    if Size(C)<=p^best then return; fi;
    S:=Omega(Centre(C),p,1);
    best:=Maximum(best,LogInt(Size(S),p));
    if best>=target or IsAbelian(C) or Size(C)<=p^(best+1) then return; fi;
    seen:=[];
    cc:=Filtered(ConjugacyClasses(C),c->Size(c)>1 and Order(Representative(c))=p);
    SortBy(cc,Size);
    for cl in cc do
      if best>=target or Size(C)<=p^best*Size(cl) then break; fi;
      x:=Representative(cl);
      D:=Centralizer(C,x);
      if not ForAny(seen,H->IsSubgroup(H,D)) then
        Add(seen,D); visit(D);
      fi;
    od;
  end;
  visit(G);
  return best;
end;;
Greedy5b:=function(G,p,a)
  local t,C,E,x,o,c;
  for t in [1..4] do
    C:=G; E:=Omega(Centre(C),p,1);
    for c in [1..24] do
      x:=Random(C); o:=Order(x);
      if o>1 then x:=x^(o/p); fi;
      if not x in E then
        C:=Centralizer(C,x);
        E:=Omega(Centre(C),p,1);
        if Size(E)>p^a then
          if not IsElementaryAbelian(E) then ScreenFail("witness"); fi;
          return true;
        fi;
      fi;
    od;
  od;
  return false;
end;;
Data5b:=function(P,p)
  return List([Size(P), Index(P,FrattiniSubgroup(P)), Size(Omega(Centre(P),p,1)),Size(Centre(P)),Exponent(Centre(P)),Exponent(P)],x->LogInt(x,p));
end;;
Check5b:=function(n,i,p)
  local P,A,Y,Z,S,F,d,r,a,b;
  P:=SmallGroup(n,i);
  A:=AutomorphismGroup(P);
  if Size(A)<>p^LogInt(Size(A),p) then return 0; fi;
  if IsAbelian(P) then
    Y:=AutSucc(P);
    a:=Rank5b(P,p,infinity);
    b:=Rank5b(Y,p,a+1);
    if b=a then Print("ABELIAN EQUALITY ",[n,i]," ",Data5b(P,p)," ",Data5b(Y,p),"\n"); fi;
    return 1;
  fi;
  Z:=Centre(P); F:=FrattiniSubgroup(P); S:=Omega(Z,p,1);
  if not IsSubgroup(F,S) then return 2; fi;
  d:=LogInt(Index(P,F),p); r:=LogInt(Size(S),p);
  if d*r>=LogInt(n,p) then return 3; fi;
  if p=2 and d*r=LogInt(n,p)-1 and NilpotencyClassOfGroup(P)>2 then return 3; fi;
  a:=Rank5b(P,p,infinity);
  if d*r>a then return 4; fi;
  Y:=AutSucc(P);
  if not IsPGroup(Y) or PrimePGroup(Y)<>p then ScreenFail("id"); fi;
  if Greedy5b(Y,p,a) then return 5; fi;
  b:=Rank5b(Y,p,a+1);
  if b>a then return 6; fi;
  if b<a then ScreenFail("rank"); fi;
  Print("EQUALITY ",[n,i]," a=",a," ",Data5b(P,p)," -> ",Data5b(Y,p),"\n");
  return 7;
end;;
Batch5b:=function(n,p,ids)
  local i,stats,c,start;
  start:=Runtime(); stats:=List([0..7],x->0);
  Print("BEGIN ",n," ",Length(ids),"\n");
  for i in ids do
    c:=1+Check5b(n,i,p);
    stats[c]:=stats[c]+1;
    if Sum(stats) mod 1000=0 then Print("PROGRESS ",n," ",i," ",stats," ms=",Runtime()-start,"\n"); fi;
  od;
  Print("TOTAL ",n," ",stats," ms=",Runtime()-start,"\n");
end;;
for n5b in [8,16,32,64,128,243,729] do
  Batch5b(n5b,SmallestRootInt(n5b),[1..NrSmallGroups(n5b)]);
od;
ScreenPass();
