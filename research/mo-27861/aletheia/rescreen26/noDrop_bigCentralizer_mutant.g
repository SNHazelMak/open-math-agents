Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

RankElementaryAbelian := function(X,p)
  local a, cls, H, d;
  a := 0;
  for cls in ConjugacyClassesSubgroups(X) do
    H := Representative(cls);
    if IsElementaryAbelian(H) then
      d := LogInt(Size(H),p);
      if p^d = Size(H) and d > a then a := d; fi;
    fi;
  od;
  return a;
end;

SocleCenter := function(X,p)
  local Z, gens;
  Z := Center(X);
  gens := Filtered(Elements(Z),z -> Order(z) <= p);
  return Subgroup(X,gens);
end;

UniqueNormalMaximum := function(P,p,aP)
  local cand;
  cand := Filtered(NormalSubgroups(P),H -> IsElementaryAbelian(H) and Size(H)=p^aP);
  if Length(cand) <> 1 then return fail; fi;
  return cand[1];
end;

POnlyOk := function(P,p,aP,M)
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
  local i,P,aP,M,A,aA,B,S,phi,Z,witness;
  for i in [1..NumberSmallGroups(n)] do
    P := SmallGroup(n,i);
    if IsAbelian(P) then continue; fi;
    Z := Center(P);
    if not IsElementaryAbelian(Z) or Size(Z) <= p then continue; fi;
    S := SocleCenter(P,p);
    phi := FrattiniSubgroup(P);
    if not IsSubgroup(phi,S) then continue; fi;
    aP := RankElementaryAbelian(P,p);
    M := UniqueNormalMaximum(P,p,aP);
    if M = fail then continue; fi;
    if not POnlyOk(P,p,aP,M) then continue; fi;

    counts[1] := counts[1]+1;
    Print("WEAKENED ",p," ",[n,i]," |P|=",Size(P)," a=",aP,"\n");

    A := AutSucc(P);
    if not IsPGroup(A) or PrimePGroup(A) <> p then continue; fi;
    aA := RankElementaryAbelian(A,p);
    if aA <> aP then continue; fi;
    if not IsAbelian(A) then
      B := AutSucc(A);
      if not IsPGroup(B) or PrimePGroup(B) <> p then continue; fi;
      if RankElementaryAbelian(B,p) <> aA then continue; fi;
      if not IsElementaryAbelian(Center(A)) then continue; fi;
      S := SocleCenter(A,p);
      phi := FrattiniSubgroup(A);
      if not IsSubgroup(phi,S) then continue; fi;
    else
      continue;
    fi;

    counts[2] := counts[2]+1;
    witness := [n,i,Size(A),aP];
    Print("INSTANCE ",p," ",[n,i]," |P|=",Size(P)," |AutP|=",Size(A)," a=",aP,"\n");
    if Size(P) <= Size(A)/p then ScreenFail(Concatenation("mutant not rejected at ",String(witness))); fi;
  od;
end;

counts2 := [0,0];
for order2 in [8,16,32,64,128] do ScreenOrder(order2,2,counts2); od;
counts3 := [0,0];
for order3 in [27,81,243,729] do ScreenOrder(order3,3,counts3); od;
Print("COUNTS p=2 weakened=",counts2[1]," full=",counts2[2],"\n");
Print("COUNTS p=3 weakened=",counts3[1]," full=",counts3[2],"\n");
if counts2[2]=0 then ScreenFail("no p=2 full instances to reject mutant"); fi;
if counts3[2]=0 then ScreenFail("no p=3 full instances to reject mutant"); fi;
ScreenPass();


