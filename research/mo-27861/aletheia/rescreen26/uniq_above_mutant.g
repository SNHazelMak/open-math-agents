Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# Compute the largest elementary order and all normal maxima with larger
# centralizer. Above cap, an explicit elementary witness suffices.
UAProfile := function(G,p,cap,needNormal)
  local result, visit, W, x;
  result := rec(top:=0, good:=[]);
  if cap < Size(G) then
    W := Omega(Center(G),p);
    for x in Reversed(AsList(Pcgs(G))) do
      x := x^QuoInt(Order(x),p);
      if not x in W and ForAll(GeneratorsOfGroup(W),y->x*y=y*x) then
        W := ClosureGroup(W,x);
      fi;
      if Size(W)>cap then result.top:=Size(W); return result; fi;
    od;
  fi;
  # Every maximum contains Omega(Z(C)) when it lies in C. If it has a
  # noncentral element, conjugate that element to its class representative
  # and descend to its centralizer. Normal maxima are unchanged by conjugacy.
  visit := function(C)
    local E, seen, cl, y, T;
    E := Omega(Center(C),p);
    if Size(E)>result.top then
      result.top:=Size(E); result.good:=[];
    fi;
    if result.top>cap then return; fi;
    if needNormal and Size(E)=result.top and Size(E)<Size(C)
       and IsNormal(G,E) and not E in result.good then
      Add(result.good,E);
    fi;
    if IsAbelian(C) then return; fi;
    seen:=[];
    for cl in ConjugacyClasses(C) do
      y:=Representative(cl);
      if Size(cl)>1 and Order(y)=p then
        T:=Centralizer(C,y);
        if not T in seen then
          Add(seen,T); visit(T);
          if result.top>cap then return; fi;
        fi;
      fi;
    od;
  end;
  visit(G);
  return result;
end;;

UAInspect := function(P,p,slack,counts)
  local u,A,v,B,w,M,Q,h,ranks;
  counts[1]:=counts[1]+1;
  if IsAbelian(P) or not IsSubgroup(FrattiniSubgroup(P),Omega(Center(P),p)) then return; fi;
  u:=UAProfile(P,p,Size(P),true);
  if IsEmpty(u.good) then return; fi;
  counts[2]:=counts[2]+1;
  A:=AutSucc(P);
  if not IsPGroup(A) or Size(A) mod p<>0 or IsAbelian(A)
     or not IsSubgroup(FrattiniSubgroup(A),Omega(Center(A),p)) then return; fi;
  counts[3]:=counts[3]+1;
  v:=UAProfile(A,p,u.top*p^slack,true);
  if AbsInt(LogInt(v.top,p)-LogInt(u.top,p))>slack or IsEmpty(v.good) then return; fi;
  counts[4]:=counts[4]+1;
  B:=AutSucc(A);
  if not IsPGroup(B) or Size(B) mod p<>0 then return; fi;
  w:=UAProfile(B,p,v.top*p^slack,false);
  ranks:=List([u.top,v.top,w.top],x->LogInt(x,p));
  if AbsInt(ranks[3]-ranks[2])>slack then return; fi;
  counts[5]:=counts[5]+1;
  for M in u.good do
    counts[6]:=counts[6]+1;
    # Subgroup correspondence; each order-p subgroup has p-1 generators.
    Q:=FactorGroup(P,M);
    h:=Number(AsList(Q),x->Order(x)=p)/(p-1);
    Print("P=",IdGroup(P)," ranks=",ranks," |M|=",Size(M)," H=",h,"\n");
    if h<>1 then ScreenFail(Concatenation("nonunique H at ",String(IdGroup(P)))); fi;
  od;
end;;

UARun := function(slack)
  local pair,p,k,n,i,counts,total;
  total:=0;
  for pair in [[2,7],[3,6]] do
    p:=pair[1]; counts:=[0,0,0,0,0,0];
    for k in [0..pair[2]] do
      n:=p^k;
      for i in [1..NrSmallGroups(n)] do
        UAInspect(SmallGroup(n,i),p,slack,counts);
      od;
      Print("through ",n," [P,M candidates,A candidates,B tests,eligible P,instances]=",counts,"\n");
    od;
    total:=total+counts[6];
  od;
  Print("instances (P,M)=",total,"\n");
  if total=0 then Print("vacuous\n"); fi;
end;;
# Mutate Edge by allowing a rank difference of at most two.
UARun(2);
ScreenPass();
