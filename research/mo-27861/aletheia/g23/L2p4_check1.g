Read("../screenlib.g");;
ScreenSelfTest();
Read("../g22/Lpg3_ids.g");;
SetPrintFormattingStatus("*stdout*",false);;

# Centralizer recursion: a largest elementary subgroup either is central
# or lies in a proper centralizer of an involution.
ea4:=function(G)
  local best,visit;
  best:=TrivialSubgroup(G);
  visit:=function(C)
    local S,cl,x,D,seen,cc;
    if Size(C)<=Size(best) then return; fi;
    S:=Omega(Centre(C),2,1);
    if Size(S)>Size(best) then best:=S; fi;
    if IsAbelian(C) or Size(C)<4*Size(best) then return; fi;
    seen:=[];
    cc:=Filtered(ConjugacyClasses(C),c->Size(c)>1 and Order(Representative(c))=2);
    SortBy(cc,Size);
    for cl in cc do
      if Size(C)<=Size(best)*Size(cl) then break; fi;
      x:=Representative(cl);
      D:=Centralizer(C,x);
      if not ForAny(seen,H->IsSubgroup(H,D)) then
        Add(seen,D);
        visit(D);
      fi;
    od;
  end;
  visit(G);
  return best;
end;;
data4:=function(P)
  local F,S,d,r,s,K;
  F:=FrattiniSubgroup(P);
  S:=Omega(Centre(P),2,1);
  if Size(F)=1 then K:=F; else K:=Omega(Centre(F),2,1); fi;
  d:=LogInt(Index(P,F),2);
  r:=LogInt(Size(S),2);
  s:=LogInt(Index(S,Intersection(S,F)),2);
  return [d,r,s,LogInt(Size(K),2)];
end;;
test4:=function(n,i)
  local P,Y,a,x,y,b;
  P:=SmallGroup(n,i);
  if IsAbelian(P) then return 0; fi;
  a:=LogInt(Size(ea4(P)),2);
  x:=data4(P);
  Y:=AutSucc(P);
  if not IsPGroup(Y) then ScreenFail("bad source ID"); fi;
  y:=data4(Y);
  b:=Maximum((y[1]-y[3])*y[2],y[1]*(y[2]-y[3]),QuoInt(y[3]^2,4));
  if b>a then return 1; fi;
  if y[3]>0 and not IsAbelian(Y) then return 3; fi;
  Print("RES ",[n,i]," a=",a," x=",x," y=",y," |Y|=",Size(Y),"\n");
  return 2;
end;;
for batch4 in LPG3_IDS do
  if batch4[1]<=128 then
    Print("BEGIN ",batch4[1],"\n");
    stats4:=Collected(List(batch4[2],i->test4(batch4[1],i)));
    Print("TOTAL ",batch4[1]," ",stats4,"\n");
  fi;
od;
ScreenPass();
