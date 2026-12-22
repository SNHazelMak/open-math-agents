Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

RequireNonconstant := true;

IsTwoGroup := function(G)
  return IsTrivial(G) or (Set(FactorsInt(Size(G))) = [2]);
end;

AutSuccCheck := function(G)
  local U,V;
  U := AutSucc(G);
  V := AutomorphismGroup(G);
  if Size(U) <> Size(V) or IsomorphismGroups(U,V) = fail then
    ScreenFail("trusted AutSucc disagrees with direct automorphism data");
  fi;
  return V;
end;

CentralTorsion := function(G,a)
  local C,e,pieces;
  C := Center(G);
  e := 2^a;
  pieces := Filtered(Elements(C),x->x^e=One(G));
  return Subgroup(G,pieces);
end;

ConcreteSucc := function(G,a)
  local U,gs,H,hgs,ims,AH,act,F,expected,one;
  U := AutSuccCheck(G);
  if Size(U)>1 and not (IsPrimePowerInt(Size(U))
                       and SmallestPrimeDivisor(Size(U))=2) then
    return fail;
  fi;
  H := CentralTorsion(G,a);
  expected := Size(H)*Size(U);
  if Size(U)=1 then
    F := H;
  else
    gs := GeneratorsOfGroup(U);
    hgs := GeneratorsOfGroup(H);
    ims := List(gs,u ->
      GroupHomomorphismByImages(H,H,hgs,List(hgs,h->Image(u,h))));
    AH := Group(ims);
    act := GroupHomomorphismByImages(U,AH,gs,ims);
    F := SemidirectProduct(U,act,H);
  fi;
  if Size(F)<>expected or not IsTwoGroup(F) then
    ScreenFail("semidirect model does not realize Hom-by-Aut");
  fi;
  if not IsPcGroup(F) then
    F := Image(IsomorphismPcGroup(F));
  fi;
  return F;
end;

CentreRank := function(G)
  return Length(AbelianInvariants(Center(G)));
end;

MinGenNumber := function(G)
  return LogInt(Index(G,FrattiniSubgroup(G)),2);
end;

HasAbelianDirectFactor := function(G)
  local D,K,subgs;
  subgs := AllSubgroups(G);
  for D in subgs do
    if Size(D)=1 or Size(D)=Size(G) or not IsAbelian(D) then
      continue;
    fi;
    for K in subgs do
      if Size(K)>1 and Size(K)<Size(G)
         and Size(Intersection(D,K))=1
         and Size(ClosureGroup(D,K))=Size(G)
         and IsTrivial(CommutatorSubgroup(D,K)) then
        return true;
      fi;
    od;
  od;
  return false;
end;

CheckCycleConclusions := function(ids,a)
  local groups,A,E,centexp,gens,i,X,Y,required;
  groups := List(ids,id->SmallGroup(id[1],id[2]));
  if RequireNonconstant and Length(Set(ids))=1 then
    return;
  fi;
  A := CyclicGroup(2^a);
  if not IsAbelian(A) or IsTrivial(A) or Exponent(A)<>2^a
     or not IsCyclic(A) then
    ScreenFail("bad concrete A");
  fi;
  centexp := List(groups,G->Exponent(Center(G)));
  if Length(Set(centexp))<>1 then
    ScreenFail("periodic cycle has no common central exponent");
  fi;
  required := Maximum(3,a+1);
  for E in centexp do
    if E<>2^LogInt(E,2) or LogInt(E,2)<required then
      ScreenFail("central exponent conclusion fails");
    fi;
  od;
  for i in [1..Length(groups)] do
    X := groups[i];
    Y := groups[RemInt(i,Length(groups))+1];
    if Size(X)<2^17 then
      ScreenFail("periodic order conclusion fails");
    fi;
    if IsAbelian(X) then
      ScreenFail("periodic nonabelian conclusion fails");
    fi;
    if MinGenNumber(X)<3 then
      ScreenFail("periodic generator conclusion fails");
    fi;
    if Size(Y)<=Size(X) and CentreRank(X)=2 then
      if not IsCyclic(A) then
        ScreenFail("rank-two edge is not cyclic-A");
      fi;
      if HasAbelianDirectFactor(X) then
        ScreenFail("rank-two edge has abelian direct factor");
      fi;
    fi;
  od;
end;

FindSmallCycle := function(G,a)
  local ids,current,next,id,p;
  ids := [];
  current := G;
  while true do
    if Size(current)>16 then
      return;
    fi;
    id := SafeId(current);
    if id=fail then
      ScreenFail("small-group identification unavailable");
    fi;
    p := Position(ids,id);
    if p<>fail then
      CheckCycleConclusions(ids{[p..Length(ids)]},a);
      return;
    fi;
    Add(ids,id);
    next := ConcreteSucc(current,a);
    if next=fail then
      return;
    fi;
    if Size(next)>256 then
      return;
    fi;
    current := next;
    if Length(ids)>6 then
      return;
    fi;
  od;
end;

# Boundary controls: a constant C2 tower is the reason the periodicity
# hypothesis says nonconstant; C4 and D8 exercise equal and strictly growing
# first edges.
C2 := SmallGroup(2,1);
if SafeId(ConcreteSucc(C2,1))<>[2,1] then
  ScreenFail("C2 control fixed point");
fi;
C4 := SmallGroup(4,1);
if SafeId(ConcreteSucc(C4,1))<>[4,2] then
  ScreenFail("C4-to-V4 edge");
fi;
D8 := SmallGroup(8,3);
if SafeId(ConcreteSucc(D8,1))<>[16,11] then
  ScreenFail("D8 hom-automorphism edge");
fi;

# A rank-two source with an abelian factor must not be a non-growing 2-group
# edge.  This directly checks the numerically nontrivial side of the final
# claim while also validating the direct-factor detector.
R2 := SmallGroup(8,2);
R2next := ConcreteSucc(R2,1);
if CentreRank(R2)<>2 or not HasAbelianDirectFactor(R2)
   or R2next=fail or Size(R2next)<=Size(R2) then
  ScreenFail("rank-two edge control");
fi;

for order in [2,4,8,16] do
  for G in AllSmallGroups(order) do
    for a in [1,2,3] do
      FindSmallCycle(G,a);
    od;
  od;
od;

ScreenPass();
