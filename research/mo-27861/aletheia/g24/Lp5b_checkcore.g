Read("../screenlib.g");;
ScreenSelfTest();
SetPrintFormattingStatus("*stdout*",false);;

# Representatives up to conjugacy (duplicates allowed during recursion).
Maxima5b:=function(G,p)
  local best,out,visit,H;
  best:=1; out:=[];
  visit:=function(C)
    local E,c,B,x,D,seen,cc;
    if Size(C)<best then return; fi;
    E:=Omega(Centre(C),p,1);
    if Size(E)>best then best:=Size(E); out:=[]; fi;
    if Size(E)=best and not E in out then Add(out,E); fi;
    if IsAbelian(C) or Size(C)<p*best then return; fi;
    seen:=[];
    cc:=Filtered(ConjugacyClasses(C),c->Size(c)>1 and Order(Representative(c))=p);
    SortBy(cc,Size);
    for c in cc do
      if Size(C)<best*Size(c) then break; fi;
      D:=Centralizer(C,Representative(c));
      if not ForAny(seen,H->IsSubgroup(H,D)) then
        Add(seen,D); visit(D);
      fi;
    od;
  end;
  visit(G);
  return out;
end;;

CoreData5b:=function(G,p)
  local Ms,cls,q;
  Ms:=Maxima5b(G,p);
  if not ForAll(Ms,IsElementaryAbelian) then ScreenFail("not elementary"); fi;
  cls:=List(Ms,M->NormalClosure(G,M));
  q:=Minimum(List(cls,N->LogInt(Size(DerivedSubgroup(N)),p)));
  return [LogInt(Size(Ms[1]),p),q,Number(Ms,M->IsNormal(G,M))];
end;;

Core5b:=function(n,i)
  local P,p,Y,x,y,Z,AA,Ms,K,L,B,cs,a,C,Q,R,pi,U,V;
  P:=SmallGroup(n,i); p:=PrimePGroup(P);
  Y:=AutSucc(P);
  if not IsPGroup(Y) or PrimePGroup(Y)<>p then ScreenFail("hypothesis"); fi;
  x:=CoreData5b(P,p); y:=CoreData5b(Y,p);
  Print("DATA ",[n,i]," [rank, cost, number normal] ",x," -> ",y,"\n");
  if x[1]<>y[1] then return; fi;
  if y[2]>Maximum(0,x[2]-1) then ScreenFail("cost"); fi;
  if x[3]>1 and RankPGroup(Centre(P))>1 then ScreenFail("uniqueness"); fi;
  AA:=GeneratorsOfGroup(AutomorphismGroup(P));
  Ms:=Filtered(Maxima5b(P,p),M->IsNormal(P,M));
  for B in Ms do
    C:=Centralizer(P,B);
    pi:=NaturalHomomorphismByNormalSubgroup(P,B);
    Q:=Image(pi); R:=Image(pi,C);
    U:=Filtered(NormalSubgroups(Q),T->IsSubgroup(R,T));
    if not ForAll(U,T->ForAll(U,W->IsSubgroup(T,W) or IsSubgroup(W,T))) then
      ScreenFail("not a chain");
    fi;
    Print("CENTRALIZER quotient ",Size(R)," chain ",SortedList(List(U,Size)),"\n");
  od;
  cs:=Filtered(Ms,M->ForAll(AA,a->Image(a,M)=M));
  Print("CHARACTERISTIC maxima ",Length(cs),"\n");
  if x[3]>0 and Length(cs)=0 then
    for B in Ms do
      K:=B;
      repeat
        L:=K; for a in AA do K:=ClosureGroup(K,Image(a,K)); od;
      until K=L;
      if Size(K)=p*Size(B) and Size(DerivedSubgroup(K))=p
          and Size(Omega(Centre(K),p,1))*p=Size(B) then
        Print("EXCEPTIONAL witness ",[Size(K),Size(Centre(K))],"\n"); return;
      fi;
    od;
    ScreenFail("exceptional");
  fi;
end;;
for item5b in [[8,2],[8,3],[256,328],[256,330]] do
  Core5b(item5b[1],item5b[2]);
od;
ScreenPass();
