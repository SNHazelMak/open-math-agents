Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# All maxima contain S. A clique of commuting order-p cosets (represented
# by order-p elements) lifts to an elementary subgroup together with S.
# A maximum contains *all* its nonidentity cosets modulo S in the clique.
QMProfile := function(X,p,S,limit)
  local s,vertices,best,q,search;
  s := Size(S);
  if s > limit then return fail; fi;
  vertices := Filtered(AsList(RightTransversal(X,S)),
                       x -> not x in S and x^p = One(X));
  best := 0;
  q := infinity;
  search := function(chosen,rest)
    local size,M,N,pivot,branch,x,tail;
    size := s*(1+Length(chosen));
    # Already too large for rank equality, even before taking the span.
    if size > limit then return true; fi;
    if size+s*Length(rest) < best then return false; fi;
    if IsEmpty(rest) then
      if size > best then best := size; q := infinity; fi;
      # A leaf missing cosets of its own span cannot be a maximum.
      if q > 0 and size = p^LogInt(size,p) then
        M := Subgroup(X,Concatenation(GeneratorsOfGroup(S),chosen));
        if Size(M) = size then
          N := NormalClosure(X,M);
          q := Minimum(q,LogInt(Size(DerivedSubgroup(N)),p));
        fi;
      fi;
      return false;
    fi;
    # A maximum extending chosen within rest either takes the pivot
    # or takes a non-neighbour. Partition by the first such choice.
    pivot := rest[1];
    branch := Concatenation([pivot],Filtered(rest,y -> pivot*y <> y*pivot));
    for x in branch do
      Remove(rest,Position(rest,x));
      tail := Filtered(rest,y -> x*y = y*x);
      if search(Concatenation(chosen,[x]),tail) then return true; fi;
    od;
    return false;
  end;
  if search([],vertices) then return fail; fi;
  if q = infinity or p^LogInt(best,p) <> best then
    ScreenFail("inconsistent clique maximum");
  fi;
  return [LogInt(best,p),q];
end;

# Cross-check the clique method by subgroup classes on a positive-cost
# near miss, its automorphism group, and a group with mixed maximum costs.
QMControl := function(X)
  local es,m,q;
  es := Filtered(List(ConjugacyClassesSubgroups(X),Representative),
                 IsElementaryAbelian);
  m := Maximum(List(es,Size));
  q := Minimum(List(Filtered(es,E -> Size(E) = m),
    E -> LogInt(Size(DerivedSubgroup(NormalClosure(X,E))),2)));
  if QMProfile(X,2,Omega(Center(X),2),Size(X)) <> [LogInt(m,2),q] then
    ScreenFail("profile disagrees with subgroup classes");
  fi;
end;
QMControl(SmallGroup(16,7));
QMControl(AutSucc(SmallGroup(16,7)));
QMControl(SmallGroup(64,31));

QMRankTolerance := 0;;
QMRun := function(p,k)
  local n,i,P,S,F,d,pp,A,aa,hits,bound;
  n := p^k;
  hits := [];
  for i in [1..NumberSmallGroups(n)] do
    P := SmallGroup(n,i);
    if IsAbelian(P) then continue; fi;
    S := Omega(Center(P),p);
    F := FrattiniSubgroup(P);
    if not IsSubgroup(F,S) then continue; fi;
    # Since S <= F, x -> x*f(xF) embeds Hom(P/F,S) additively
    # into Aut(P). Its directly computed order rules out many ties.
    d := LogInt(Index(P,F),p);
    if Size(S)^d >= n*p^QMRankTolerance then continue; fi;
    pp := QMProfile(P,p,S,n);
    if Size(S)^d > p^(pp[1]+QMRankTolerance) then continue; fi;
    if not IsPGroup(AutomorphismGroup(P)) then continue; fi;
    A := AutSucc(P);
    if Size(A) <> p^LogInt(Size(A),p) then continue; fi;
    aa := QMProfile(A,p,Omega(Center(A),p),p^(pp[1]+QMRankTolerance));
    if aa = fail or AbsInt(aa[1]-pp[1]) > QMRankTolerance then continue; fi;
    Add(hits,[pp[1],pp[2],aa[2]]);
    bound := Maximum(0,pp[2]-1);
    if aa[2] > bound then
      ScreenFail(Concatenation("P=",String([n,i])," |Aut|=",String(Size(A)),
        " [a,q](P)=",String(pp)," [a,q](Aut)=",String(aa),
        " bound=",String(bound)));
    fi;
  od;
  Print("order=",n," hits=",Length(hits)," [a,qP,qAut] counts=",Collected(hits),"\n");
  return Length(hits);
end;

QMTotals := List([[2,7],[3,6],[5,5]],pair ->
  Sum([3..pair[2]],k -> QMRun(pair[1],k)));;
Print("p=2,3,5 hits=",QMTotals," total=",Sum(QMTotals),"\n");
if Sum(QMTotals) = 0 then ScreenFail("vacuous screen"); fi;
ScreenPass();
