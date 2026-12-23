Read("../screenlib.g");;
ScreenSelfTest();
SetPrintFormattingStatus("*stdout*",false);;

# Residues of check1. The new theorem needs only a witnessed subgroup
# of Aut(P) of rank > a(P), and nonabelian Aut(P), for the second step.
res4:=[[8,3,2],[16,11,3],[32,6,3],[32,7,3],[64,23,4],[64,199,4],[64,215,4],
  [128,87,3],[128,144,3],[128,470,4],[128,471,5],[128,513,5],[128,515,5],
  [128,543,4],[128,551,5],[128,552,4],[128,554,4],[128,560,4],[128,561,4],
  [128,562,3],[128,570,3],[128,859,4],[128,860,4],[128,866,4],[128,1040,5],
  [128,1041,5],[128,1047,5],[128,1615,4],[128,1653,4],[128,2157,5],[128,2177,5]];;

# Early exit as soon as a witness is found.
find4:=function(G,a)
  local best,visit;
  best:=TrivialSubgroup(G);
  visit:=function(C)
    local S,cl,x,D,seen,cc;
    if Size(C)<=Size(best) or Size(best)>2^a then return; fi;
    S:=Omega(Centre(C),2,1);
    if Size(S)>Size(best) then best:=S; fi;
    if IsAbelian(C) or Size(C)<4*Size(best) or Size(best)>2^a then return; fi;
    seen:=[];
    cc:=Filtered(ConjugacyClasses(C),c->Size(c)>1 and Order(Representative(c))=2);
    SortBy(cc,Size);
    for cl in cc do
      if Size(C)<=Size(best)*Size(cl) or Size(best)>2^a then break; fi;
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
check4:=function(row)
  local P,Y,E,a,d,r,s,F,S,b;
  P:=SmallGroup(row[1],row[2]);
  a:=row[3];
  if Size(find4(P,10))<>2^a then ScreenFail("input rank"); fi;
  Y:=AutSucc(P);
  if not IsPGroup(Y) or IsAbelian(Y) then ScreenFail("residual hypothesis"); fi;
  F:=FrattiniSubgroup(P);
  S:=Omega(Centre(P),2,1);
  d:=LogInt(Index(P,F),2);
  r:=LogInt(Size(S),2);
  s:=LogInt(Index(S,Intersection(S,F)),2);
  b:=Maximum((d-s)*r,d*(r-s));
  if b>a then
    Print(row," first-step shifts ",b,"\n");
    return;
  fi;
  E:=find4(Y,a);
  if not IsElementaryAbelian(E) then ScreenFail("bad elementary witness"); fi;
  Print(row," first-step witness ",LogInt(Size(E),2),"\n");
  if Size(E)<=2^a and row[1]>8 then Print("UNRESOLVED ",row,"\n"); fi;
end;;
Perform(res4,check4);
ScreenPass();
