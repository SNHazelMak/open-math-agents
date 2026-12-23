Read("../screenlib.g");
ScreenSelfTest();

# Adapted from g21/Ltw2_check3.g. Return the actual split factors too.
SplitTwist := function(P, inv)
  local B, iso, H, parts, M, labels, gens, i, f, acts, mu, Y, pc;
  B := AutomorphismGroup(P);
  iso := IsomorphismPcGroup(B);
  H := Image(iso);
  parts := List(inv, m -> Omega(Centre(P), 2, LogInt(m, 2)));
  M := DirectProduct(parts);
  labels := [];
  for i in [1..Length(parts)] do
    Append(labels, List(GeneratorsOfGroup(parts[i]), z -> [i, z]));
  od;
  gens := List(labels, p -> Image(Embedding(M, p[1]), p[2]));
  f := a -> GroupHomomorphismByImages(M, M, gens,
      List(labels, p -> Image(Embedding(M, p[1]), Image(a, p[2]))));
  acts := List(GeneratorsOfGroup(H), h -> f(PreImagesRepresentative(iso, h)));
  mu := GroupHomomorphismByImages(H, Group(acts,IdentityMapping(M)), GeneratorsOfGroup(H), acts);
  Y := SemidirectProduct(H, mu, M);
  pc := IsomorphismPcGroup(Y);
  return [Image(pc), Image(pc,Image(Embedding(Y,1))), Image(pc,Image(Embedding(Y,2)))];
end;;

# Return an actual largest elementary subgroup, via centralizer recursion
# as in g21/Lop2_v1_lib.g. All inputs are binary.
LargestEA := function(G)
  local best, recur;
  best := TrivialSubgroup(G);
  recur := function(C)
    local S, cl, x;
    S := Omega(Centre(C),2,1);
    if Size(S)>Size(best) then best:=S; fi;
    if Size(C)<=Size(best) or IsAbelian(C) then return; fi;
    for cl in ConjugacyClasses(C) do
      x:=Representative(cl);
      if Order(x)=2 and not x in S then recur(Centralizer(C,x)); fi;
    od;
  end;
  recur(G);
  return best;
end;;

TestTwist := function(P, inv, stats)
  local parts, Y, B, M, U, W, Z, D, max, z, gens, t, J, I, E, S, a, b, caseid;
  parts:=SplitTwist(P,inv); Y:=parts[1]; B:=parts[2]; M:=parts[3];
  a:=LogInt(Size(LargestEA(P)),2);
  E:=LargestEA(Y); b:=LogInt(Size(E),2);
  if b<a+(Length(inv)-1)*RankPGroup(Centre(P)) then ScreenFail("weak growth"); fi;
  stats.n:=stats.n+1;
  if b=a then stats.tie:=stats.tie+1; fi;
  if IsAbelian(P) and Exponent(P)>2 and b<=a then ScreenFail("inversion"); fi;
  if IsAbelian(P) or IsAbelian(Y) then return; fi;
  Z:=Centre(Y); U:=Intersection(Z,M); W:=Intersection(Z,B);
  if Size(U)*Size(W)<>Size(Z) or Size(W)=1 or Size(U)=1 then ScreenFail("centre"); fi;
  if M<>U then
    caseid:=1; D:=ClosureGroup(B,U); z:=First(W,x->Order(x)=2);
  else
    caseid:=2; D:=ClosureGroup(M,W); z:=First(U,x->Order(x)=2);
  fi;
  # Character kernel is a maximal subgroup containing D.
  max:=First(MaximalSubgroups(Y),H->IsSubgroup(H,D));
  if max=fail then ScreenFail("character"); fi;
  gens:=GeneratorsOfGroup(Y);
  t:=GroupHomomorphismByImages(Y,Y,gens,List(gens,function(x)
    if x in max then return x; else return x*z; fi;
  end));
  if t=fail or not IsBijective(t) or Order(t)<>2 or
      not ForAll(GeneratorsOfGroup(Z),x->Image(t,x)=x) then ScreenFail("shift"); fi;
  I:=Group(List(gens,x->ConjugatorAutomorphism(Y,x)));
  if t in I or not ForAll(GeneratorsOfGroup(I),i->i*t=t*i) then ScreenFail("outer"); fi;
  J:=Group(Concatenation([t],List(GeneratorsOfGroup(E),x->ConjugatorAutomorphism(Y,x))));
  S:=Omega(Z,2,1);
  if Size(J)*Size(S)<>2*Size(E) or not IsElementaryAbelian(J) or
      not ForAll(GeneratorsOfGroup(J),j->ForAll(GeneratorsOfGroup(S),s->Image(j,s)=s))
      then ScreenFail("strict rank witness"); fi;
  stats.shifts[caseid]:=stats.shifts[caseid]+1;
  if stats.shifts[caseid]<=2 or b=a then
    Print("branch ",caseid," P=",SafeId(P)," twist=",inv," |Y|=",Size(Y),
      " ranks=",a,",",b,",>=",LogInt(Size(J)*Size(S)^Length(inv),2),"\n");
  fi;
end;;

stats:=rec(n:=0,tie:=0,shifts:=[0,0]);;
P:=fail;;
for ord in [2,4,8,16,32,64] do
  for idx in [1..NrSmallGroups(ord)] do
    P:=SmallGroup(ord,idx);;
    if IsPGroup(AutomorphismGroup(P)) then
      for inv in [[2],[4],[2,2]] do
        if Size(AutomorphismGroup(P))*Product(inv,m->Size(Omega(Centre(P),2,LogInt(m,2))))<=512 then
          TestTwist(P,inv,stats);
        fi;
      od;
    fi;
  od;
  Print("through ",ord,": ",stats,"\n");
od;
if Minimum(stats.shifts)=0 then ScreenFail("missing branch"); fi;
ScreenPass();
