Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

OrderPRepresentatives := function(X,p)
  local elements,reps,pos,x,powers;
  elements := Elements(X);
  reps := [];
  for pos in [1..Length(elements)] do
    x := elements[pos];
    if Order(x)=p then
      powers := List([1..p-1],k -> PositionSorted(elements,x^k));
      if pos=Minimum(powers) then Add(reps,x); fi;
    fi;
  od;
  return reps;
end;

HasElementaryRank := function(X,p,target)
  local reps,commute,Search;
  if target=0 then return true; fi;
  reps := OrderPRepresentatives(X,p);
  commute := List(reps,x -> List(reps,y -> x*y=y*x));
  Search := function(elements,start,depth,chosen)
    local choices,i,j,newElements;
    if depth=target then return true; fi;
    if start>Length(reps) then return false; fi;
    choices := [];
    for j in [start..Length(reps)] do
      if PositionSet(elements,reps[j])=fail
        and ForAll(chosen,i -> commute[i][j]) then
        Add(choices,j);
      fi;
    od;
    if Length(choices)<target-depth then return false; fi;
    for i in [1..Length(choices)-target+depth+1] do
      j := choices[i];
      newElements := Set(Concatenation(elements,
        Concatenation(List([1..p-1],
          k -> List(elements,x -> x*reps[j]^k)))));
      if Search(newElements,j+1,depth+1,Concatenation(chosen,[j])) then
        return true;
      fi;
    od;
    return false;
  end;
  if Length(reps)<target then return false; fi;
  return Search(Set([One(X)]),1,0,[]);
end;

NormalMaximumInfo := function(X,p)
  local normals,ranks,d,maxima;
  normals := Filtered(NormalSubgroups(X),H -> IsElementaryAbelian(H));
  if normals=[] then return fail; fi;
  ranks := List(normals,H -> LogInt(Size(H),p));
  d := Maximum(ranks);
  maxima := Filtered([1..Length(normals)],i -> ranks[i]=d);
  if Length(maxima)<>1 or HasElementaryRank(X,p,d+1) then return fail; fi;
  return [d,1,normals[maxima[1]]];
end;

RankEquals := function(X,p,d)
  return HasElementaryRank(X,p,d)
    and not HasElementaryRank(X,p,d+1);
end;

SocleCenter := function(X,p)
  local Z, gens;
  Z := Center(X);
  gens := Filtered(Elements(Z),z -> Order(z) <= p);
  return Subgroup(X,gens);
end;

POnlyOk := function(P,p,M)
  local Z,S,phi,C;
  Z := Center(P);
  if not IsElementaryAbelian(Z) or Size(Z) <= p then return false; fi;
  phi := FrattiniSubgroup(P);
  S := SocleCenter(P,p);
  if not IsSubgroup(phi,S) then return false; fi;
  C := Centralizer(P,M);
  if not IsSubgroup(C,M) or Size(C) <= Size(M) then return false; fi;
  return true;
end;

ScreenOrder := function(n,p,counts)
  local i,P,maxinfo,aP,M,A,aA,B,S,phi,Z,witness;
  for i in [1..NumberSmallGroups(n)] do
    P := SmallGroup(n,i);
    if IsAbelian(P) then continue; fi;
    Z := Center(P);
    if not IsElementaryAbelian(Z) or Size(Z) <= p then continue; fi;
    S := SocleCenter(P,p);
    phi := FrattiniSubgroup(P);
    if not IsSubgroup(phi,S) then continue; fi;
    maxinfo := NormalMaximumInfo(P,p);
    if maxinfo = fail then continue; fi;
    aP := maxinfo[1];
    M := maxinfo[3];
    if M = fail then continue; fi;
    if not POnlyOk(P,p,M) then continue; fi;

    counts[1] := counts[1]+1;
    A := AutSucc(P);
    if Size(A) > p*Size(P) then
      counts[4] := counts[4]+1;
      if counts[4]=1 then
        Print("MUTANT COUNTEREXAMPLE ",p," ",[n,i],
          " |P|=",Size(P)," |AutP|=",Size(A),"\n");
      fi;
    fi;
    if not IsPGroup(A) or PrimePGroup(A) <> p then continue; fi;
    if not RankEquals(A,p,aP) then continue; fi;
    counts[2] := counts[2]+1;
    Print("WEAKENED ",p," ",[n,i]," |P|=",Size(P)," |AutP|=",Size(A)," a=",aP,"\n");
    aA := aP;
    if not IsAbelian(A) then
      B := AutSucc(A);
      if not IsPGroup(B) or PrimePGroup(B) <> p then continue; fi;
      if not RankEquals(B,p,aA) then continue; fi;
      if not IsElementaryAbelian(Center(A)) then continue; fi;
      S := SocleCenter(A,p);
      phi := FrattiniSubgroup(A);
      if not IsSubgroup(phi,S) then continue; fi;
    else
      continue;
    fi;

    counts[3] := counts[3]+1;
    witness := [n,i,Size(A),aP];
    Print("INSTANCE ",p," ",[n,i]," |P|=",Size(P)," |AutP|=",Size(A)," a=",aP,"\n");
  od;
end;

counts2 := [0,0,0,0];
for order2 in [8,16,32,64,128] do ScreenOrder(order2,2,counts2); od;
counts3 := [0,0,0,0];
for order3 in [27,81,243,729] do ScreenOrder(order3,3,counts3); od;
Print("COUNTS p=2 P-only=",counts2[1]," weakened=",counts2[2],
  " full=",counts2[3]," rejected=",counts2[4],"\n");
Print("COUNTS p=3 P-only=",counts3[1]," weakened=",counts3[2],
  " full=",counts3[3]," rejected=",counts3[4],"\n");
if counts2[4]+counts3[4]=0 then ScreenFail("mutant survived"); fi;
ScreenFail("mutant rejected by strengthened A-bound counterexample");


