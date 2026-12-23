# A4 independent stress test of L2p4: a_p(Aut P) >= a_p(P) for nonabelian p-groups P.
Read("../../screenlib.g");;
ScreenSelfTest();
SetPrintFormattingStatus("*stdout*",false);;

# Exact elementary p-rank (with optional early exit at target) by centralizer recursion.
A4Rank:=function(G,p,target)
  local best,visit;
  best:=0;
  visit:=function(C)
    local S,cc,cl,x,D,seen;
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

# Cheap certified lower bounds from central shift families (independent of L2p4).
A4Shift:=function(P,p)
  local F,S,d,r,s;
  F:=FrattiniSubgroup(P);
  S:=Omega(Centre(P),p,1);
  d:=LogInt(Index(P,F),p);
  r:=LogInt(Size(S),p);
  s:=LogInt(Index(S,Intersection(S,F)),p);
  return Maximum((d-s)*r,d*(r-s));
end;;

# Sylow p-subgroup of Aut P as a pc group, plus flag whether Aut P is a p-group.
A4SylAut:=function(P,p)
  local A,n,iso,Q;
  A:=AutomorphismGroup(P);
  n:=Size(A);
  if n=p^Length(Filtered(FactorsInt(n),q->q=p)) then
    return [true,Image(IsomorphismPcGroup(A)),n];
  fi;
  iso:=IsomorphismPermGroup(A);
  Q:=SylowSubgroup(Image(iso),p);
  return [false,Image(IsomorphismPcGroup(Q)),n];
end;;

A4Stats:=rec();;
A4Bump:=function(key)
  if not IsBound(A4Stats.(key)) then A4Stats.(key):=0; fi;
  A4Stats.(key):=A4Stats.(key)+1;
end;;

# mode "full": compute Aut always and classify strict/equal; mode "fast": use shift prefilter.
A4Test:=function(n,i,p,mode)
  local P,a,sb,X,b,tag;
  P:=SmallGroup(n,i);
  if IsAbelian(P) then A4Bump("abelian"); return; fi;
  a:=A4Rank(P,p,infinity);
  sb:=A4Shift(P,p);
  if mode="fast" and sb>a then A4Bump("shiftstrict"); return; fi;
  X:=A4SylAut(P,p);
  b:=A4Rank(X[2],p,a+1);
  if X[1] then tag:="pAut"; else tag:="nonpAut"; fi;
  if b<a then
    Print("VIOLATION ",[n,i]," a=",a," aAut=",b," ",tag,"\n");
    A4Bump(Concatenation(tag,"_VIOLATION"));
  elif b=a then
    Print("EQUAL ",[n,i]," a=",a," ",tag," |Aut|=",X[3],"\n");
    A4Bump(Concatenation(tag,"_equal"));
  else
    A4Bump(Concatenation(tag,"_strict"));
  fi;
end;;

A4Run:=function(n,p,lo,hi,mode)
  local i,t;
  t:=Runtime(); A4Stats:=rec();
  for i in [lo..Minimum(hi,NrSmallGroups(n))] do
    A4Test(n,i,p,mode);
    if i mod 100=0 then Print("PROGRESS ",[n,i]," ",A4Stats,"\n"); fi;
  od;
  Print("DONE ",[n,lo,hi,mode]," stats=",A4Stats," ms=",Runtime()-t,"\n");
end;;
