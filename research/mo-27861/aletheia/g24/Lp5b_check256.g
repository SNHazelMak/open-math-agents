Read("../screenlib.g");;
ScreenSelfTest();
Read("../g21/Ltw2_ids256.g");;
SetPrintFormattingStatus("*stdout*",false);;
Reset(GlobalMersenneTwister,524);;
RankExact5b:=function(G,p,target)
  local best,visit;
  best:=0;
  visit:=function(C)
    local S,cl,D,seen,cc;
    if Size(C)<=p^best then return; fi;
    S:=Omega(Centre(C),p,1);
    best:=Maximum(best,LogInt(Size(S),p));
    if best>=target or IsAbelian(C) or Size(C)<=p^(best+1) then return; fi;
    seen:=[];
    cc:=Filtered(ConjugacyClasses(C),c->Size(c)>1 and Order(Representative(c))=p);
    SortBy(cc,Size);
    for cl in cc do
      if best>=target or Size(C)<=p^best*Size(cl) then break; fi;
      D:=Centralizer(C,Representative(cl));
      if not ForAny(seen,H->IsSubgroup(H,D)) then
        Add(seen,D); visit(D);
      fi;
    od;
  end;
  visit(G); return best;
end;;
GreedyStrict5b:=function(G,p,a)
  local t,C,E,x,o,c;
  for t in [1..3] do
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
Check256b:=function(i)
  local P,Y,Z,F,Q,d,r,a,b,v,c;
  P:=SmallGroup(256,i);
  d:=RankPGroup(P);
  if d>=5 and not IsAbelian(P) then return 1; fi;
  if IsAbelian(P) then
    Y:=AutSucc(P);
    a:=RankExact5b(P,2,infinity);
    if RankExact5b(Y,2,a+1)=a then Print("ABELIAN EQUALITY ",i,"\n"); fi;
    return 2;
  fi;
  Z:=Centre(P); r:=RankPGroup(Z);
  F:=FrattiniSubgroup(P);
  if not IsSubgroup(F,Omega(Z,2,1)) then return 3; fi;
  if d*(r+1)>9 then return 4; fi;
  Q:=P/Z; b:=RankPGroup(Centre(Q));
  if b<(d-1)*r then return 5; fi;
  v:=RankExact5b(F,2,infinity)+1;
  if v<d*r then return 6; fi;
  c:=RankExact5b(Q,2,v-d*r+b+1)+d*r-b;
  if c>v then return 7; fi;
  a:=RankExact5b(P,2,v+1);
  if a>v or a<c then return 8; fi;
  Y:=AutSucc(P);
  if not IsPGroup(Y) or PrimePGroup(Y)<>2 then ScreenFail("id"); fi;
  if GreedyStrict5b(Y,2,a) then return 9; fi;
  c:=RankExact5b(Y,2,a+1);
  if c>a then return 10; fi;
  if c<a then ScreenFail("rank"); fi;
  Print("EQUALITY ",[256,i]," a=",a," |Y|=",Size(Y),"\n");
  return 11;
end;;
FastBatch5b:=function(lo,hi)
  local ids,i,stats,c,start;
  start:=Runtime(); stats:=List([1..11],x->0);
  ids:=Filtered(LTW_IDS256,j->lo<=j and j<=hi);
  Print("BEGIN ",[lo,hi]," ",Length(ids),"\n");
  for i in ids do
    c:=Check256b(i); stats[c]:=stats[c]+1;
    if Sum(stats) mod 1000=0 then Print("PROGRESS ",i," ",stats," ms=",Runtime()-start,"\n"); fi;
  od;
  Print("TOTAL ",[lo,hi]," ",stats," ms=",Runtime()-start,"\n");
end;;
FastBatch5b(lo5b,hi5b);
ScreenPass();
