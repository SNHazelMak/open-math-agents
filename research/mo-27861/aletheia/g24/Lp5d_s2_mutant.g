Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# A maximum elementary subgroup contains the order-p part of the center.
# A vertex represents a line modulo that center with an order-p lift.
# A clique of k lines generates at least 1+(p-1)k cosets; all lines of
# a maximum elementary subgroup form a clique, so the optimum is exact.
LpAutRank := function(A,p)
  local Z0,T,lines,i,x,n,adj,j,all,best,visit,rank;
  Z0 := Omega(Center(A),p);
  T := RightTransversal(A,Z0);
  lines := [];
  for i in [1..Length(T)] do
    x := T[i];
    if Order(x)=p and not x in Z0 and
       ForAll([2..p-1],k->PositionCanonical(T,x^k)>i) then
      Add(lines,x);
    fi;
  od;
  n := Length(lines);
  all := [1..n];
  adj := List(all,k->BlistList(all,[k]));
  for i in all do
    for j in [1..i-1] do
      if lines[i]*lines[j]=lines[j]*lines[i] then
        adj[i][j] := true;
        adj[j][i] := true;
      fi;
    od;
  od;
  best := 0;
  visit := function(S)
    local len,pivot,count,k,nb,branches,B;
    len := SizeBlist(S);
    if len<=best then return; fi;
    pivot := fail;
    count := 0;
    for k in ListBlist(all,S) do
      nb := SizeBlist(IntersectionBlist(S,adj[k]));
      if nb<len and nb>count then pivot := k; count := nb; fi;
    od;
    if pivot=fail then best := len; return; fi;
    # A maximal clique contains the pivot or one of its non-neighbors.
    branches := ListBlist(all,DifferenceBlist(S,adj[pivot]));
    Add(branches,pivot);
    for B in Set(List(branches,k->IntersectionBlist(S,adj[k]))) do
      visit(B);
    od;
  end;
  visit(BlistList(all,all));
  rank := LogInt(1+(p-1)*best,p);
  if p^rank<>1+(p-1)*best then ScreenFail("inconsistent clique size"); fi;
  return rank+LogInt(Size(Z0),p);
end;;

# Compute Z^1 by propagating formal generator values over the Cayley
# graph of Q=P/N. Each edge not in the spanning tree gives linear
# constraints via f(xy)=f(x)^y+f(y). Compute B^1 separately by conjugation.
LpH1 := function(P,N,p)
  local proj,Q,Y,U,pc,d,s,K,lifts,action,principal,blocks,elts,paths,
        todo,a,b,i,j,edge,rows;
  if N=P then return 0; fi;
  proj := NaturalHomomorphismByNormalSubgroup(P,N);
  Q := Image(proj);
  Y := MinimalGeneratingSet(Q);
  U := Omega(Center(N),p);
  pc := Pcgs(U);
  d := Length(pc);
  s := d*Length(Y);
  K := GF(p);
  lifts := List(Y,y->PreImagesRepresentative(proj,y));
  action := List(lifts,y->List(pc,v->ExponentsOfPcElement(pc,v^y))*One(K));
  principal := List(pc,v->Concatenation(List(lifts,
      y->ExponentsOfPcElement(pc,v^-1*v^y))))*One(K);
  blocks := List([1..Length(Y)],i->
      IdentityMat(s,K){[1..s]}{[(i-1)*d+1..i*d]});
  elts := AsSSortedList(Q);
  a := PositionSorted(elts,One(Q));
  paths := [];
  paths[a] := NullMat(s,d,K);
  todo := [a];
  rows := [];
  j := 1;
  while j<=Length(todo) do
    a := todo[j];
    j := j+1;
    for i in [1..Length(Y)] do
      b := PositionSorted(elts,elts[a]*Y[i]);
      edge := paths[a]*action[i]+blocks[i];
      if IsBound(paths[b]) then
        Append(rows,TransposedMat(edge-paths[b]));
      else
        paths[b] := edge;
        Add(todo,b);
      fi;
    od;
  od;
  if Length(todo)<>Size(Q) then ScreenFail("Cayley traversal incomplete"); fi;
  return s-RankMat(rows)-RankMat(principal);
end;;

LpInspect := function(P,p)
  local id,A,F,r,cc,m,a,b,ts,hs,M,N,h,t,normals;
  if not IsOddInt(p) or not IsPrimeInt(p) or not IsPGroup(P) or
     Size(P) mod p<>0 or IsAbelian(P) then ScreenFail("invalid input"); fi;
  A := AutSucc(P);
  if IsEvenInt(Size(A)) then return false; fi;
  id := IdGroup(P);
  F := FrattiniSubgroup(P);
  r := LogInt(Size(Omega(Center(P),p)),p);
  cc := Filtered(List(ConjugacyClassesSubgroups(P),Representative),
                 IsElementaryAbelian);
  m := Maximum(List(cc,Size));
  cc := Filtered(cc,M->Size(M)=m);
  a := LogInt(m,p);
  if LpAutRank(P,p)<>a then ScreenFail("rank methods disagree"); fi;
  b := LpAutRank(SylowSubgroup(A,p),p);
  ts := [];
  # Use the Frattini codimension of M for t and the central p-rank for r.
  for M in cc do
    t := LogInt(Index(P,ClosureGroup(F,M)),p);
    AddSet(ts,t);
    if b<a+(t-1)*r then
      ScreenFail(Concatenation("Frattini bound ",String([id,a,t,r,b])));
    fi;
  od;
  # Containment in N is constant on a conjugacy class because N is normal.
  normals := Filtered(NormalSubgroups(P),N->ForAny(cc,M->IsSubset(N,M)));
  hs := [];
  for N in normals do
    h := LpH1(P,N,p);
    AddSet(hs,h);
    if b<a-r+h+1 then
      ScreenFail(Concatenation("H1 bound ",String([id,Size(N),a,r,h,b])));
    fi;
  od;
  Print(id," a=",a," b=",b," r=",r," ts=",ts," H1=",hs,
        " N=",Length(normals),"\n");
  if id in [[729,90],[2187,119]] and b<=a then
    ScreenFail(Concatenation("residual not strict ",String(id)));
  fi;
  return true;
end;;

for LpId in [[729,90],[2187,119],[3125,38],[2187,18],[2187,47],
             [2187,68],[2187,89],[2187,167],[2187,170],[2187,198],
             [2187,241],[2187,242],[2187,254],[2187,255],[2187,261],
             [2187,373]] do
  if not LpInspect(SmallGroup(LpId),SmallestRootInt(LpId[1])) then
    ScreenFail("expected odd automorphism group");
  fi;
od;
for LpIndex in [1..NumberSmallGroups(729)] do
  LpP := SmallGroup(729,LpIndex);
  if LpIndex<>90 and not IsAbelian(LpP) and
     IsOddInt(Size(AutomorphismGroup(LpP))) then
    LpInspect(LpP,3);
  fi;
od;
ScreenPass();
