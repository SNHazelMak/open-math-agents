Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# Return max(best, p-rank(A)) for a p-group A. Every elementary abelian
# subgroup lies in Omega and either lies in its center or, up to conjugacy,
# lies in the centralizer of one of the noncentral order-p representatives.
L4Rank := function(A,p,best)
  local G,classes,c,x,C,seen;
  G := Omega(A,p);
  if IsElementaryAbelian(G) then return Maximum(best,LogInt(Size(G),p)); fi;
  best := Maximum(best,LogInt(Size(Omega(Center(G),p)),p));
  if Size(G) <= p^(best+1) then return best; fi;
  classes := Filtered(ConjugacyClasses(G),
                      c -> Size(c)>1 and Order(Representative(c))=p);
  SortBy(classes,Size);
  seen := [];
  for c in classes do
    if Size(G) <= Size(c)*p^best then break; fi;
    x := Representative(c);
    # If x centralizes a previous centralizer of the same index, they coincide.
    if not ForAny(seen,D -> Size(D)*Size(c)=Size(G) and x in Center(D)) then
      C := Centralizer(G,x);
      Add(seen,C);
      best := L4Rank(C,p,best);
    fi;
  od;
  return best;
end;;

# Column coordinates. Solve f(xy) = y.f(x) + f(y) on the entire quotient
# for every generator y; iteration then gives the equation for every y.
L4H1 := function(V,els,acts,k,p)
  local F,n,id,blocks,eqns,principal,x,y,z,j,row;
  F := GF(p);
  n := Length(els);
  id := IdentityMat(k,F);
  blocks := List([1..n],i -> [(i-1)*k+1..i*k]);
  eqns := [];
  for y in List(MinimalGeneratingSet(V),v -> Position(els,v)) do
    for x in [1..n] do
      z := Position(els,els[x]*els[y]);
      row := NullMat(k,n*k,F);
      for j in [1..k] do
        row[j]{blocks[z]} := id[j];
        row[j]{blocks[x]} := row[j]{blocks[x]} - acts[y][j];
        row[j]{blocks[y]} := row[j]{blocks[y]} - id[j];
      od;
      Append(eqns,row);
    od;
  od;
  principal := Concatenation(List(acts,m -> m-id));
  return n*k - RankMat(eqns) - RankMat(principal);
end;;

L4Case := function(P,p,label)
  local A,check,phi,proj,V,S,K,r,k,d,els,lifts,basis,acts,h,ea,a,maxima,t,b,
        delta,cert,rhos,i,g,N,rho,commImage,j,fixed,strict;
  check := function(test,reason)
    if not test then ScreenFail(Concatenation(label,": ",reason)); fi;
  end;
  check(IsPrimeInt(p) and p>2 and IsPGroup(P) and Size(P)=p^LogInt(Size(P),p),
        "invalid p-group sample");
  A := AutSucc(P);
  check(IsOddInt(Size(A)),"invalid sample: even automorphism order");
  check(not IsAbelian(P),Concatenation("predicted nonabelian, but abelian; |P|=",
        String(Size(P)),", |Aut P|=",String(Size(A)),", p=",String(p)));
  phi := FrattiniSubgroup(P);
  proj := NaturalHomomorphismByNormalSubgroup(P,phi);
  V := Image(proj);
  S := Omega(Center(P),p);
  K := Omega(Center(phi),p);
  d := LogInt(Size(V),p);
  r := LogInt(Size(S),p);
  k := LogInt(Size(K),p);
  check(IsSubgroup(phi,S) and IsSubgroup(K,S) and Centralizer(K,P)=S,
        "S containment or fixed space");
  check(IsElementaryAbelian(V) and IsElementaryAbelian(K) and IsNormal(P,K)
        and IsSubgroup(Centralizer(P,K),phi),"quotient action");
  els := Elements(V);
  lifts := List(els,v -> PreImagesRepresentative(proj,v));
  basis := Pcgs(K);
  acts := List(lifts,x -> TransposedMat(List(basis,
              u -> ExponentsOfPcElement(basis,u^x))*One(GF(p))));
  h := L4H1(V,els,acts,k,p);
  # Projection dimension and the two subgroup inclusions are conjugacy invariant.
  ea := Filtered(List(ConjugacyClassesSubgroups(P),Representative),IsElementaryAbelian);
  a := LogInt(Maximum(List(ea,Size)),p);
  maxima := Filtered(ea,M -> Size(M)=p^a);
  t := Maximum(List(maxima,M -> LogInt(Size(Image(proj,M)),p)));
  b := L4Rank(SylowSubgroup(A,p),p,0);
  delta := a-b;
  strict := b>a;
  rhos := [];
  # A lift represents the entire coset because Phi centralizes K.
  for i in [1..Length(els)] do
    if els[i]=One(V) then continue; fi;
    g := lifts[i];
    N := acts[i]-IdentityMat(k,GF(p));
    rho := RankMat(N^(p-1));
    AddSet(rhos,rho);
    commImage := Elements(K);
    for j in [1..p-1] do commImage := Set(commImage,u -> Comm(u,g)); od;
    check(Size(commImage)=p^rho and IsZero(N^p),"norm vs commutators");
    fixed := LogInt(Size(Centralizer(K,g)),p);
    check(fixed=k-RankMat(N),"fixed dimension");
    check(h >= r-rho,Concatenation("(1) h=",String(h),", r=",String(r),
          ", rho=",String(rho),", quotient element ",String(els[i])));
    check(b>=a-rho,"(2) pointwise rank");
    if delta>=1 then
      check(rho>=delta and fixed<=k-delta*(p-1),"(3) Jordan blocks / fixed space");
    fi;
  od;
  cert := 0 in rhos;
  check(b>=a-Maximum(0,r-h) and (not cert or b>=a),"(2) rank or certificate");
  if t>=1 then
    check(b>=a+(t-1)*r,"(2) positive t");
  else
    check(b>=a-r+h,"(2) zero t");
  fi;
  if delta>=1 then
    check(t=0 and ForAll(maxima,M -> IsSubgroup(M,K) and IsSubgroup(phi,M)),
          "(3) maxima");
    check(h<=r-delta and not cert and Centralizer(P,K)=phi and
          Centralizer(P,phi)=Center(phi),"(3) cohomology or centralizers");
  fi;
  check(not (t>=2 or d*r>a or (t=0 and h>r)) or strict,"(4) strictness");
  Print(label," |Aut|=",Size(A)," d,k,r,h=", [d,k,r,h]," a,b,t=",[a,b,t],
        " rho=",rhos,"\n");
  return rec(P:=P,A:=A,a:=a,b:=b,cert:=cert,t:=t,h:=h,r:=r,d:=d);
end;;

# Check closed paths among the sampled groups; do not assume a cycle exists.
L4Orbits := function(cases)
  local start,path,x,cycle;
  for start in cases do
    path := [];
    x := start;
    while x<>fail and not x in path do
      Add(path,x);
      x := First(cases,y -> Size(y.P)=Size(x.A) and IsomorphismGroups(x.A,y.P)<>fail);
    od;
    if x<>fail then
      cycle := path{[Position(path,x)..Length(path)]};
      if ForAll(cycle,y -> y.cert) and not ForAll(cycle,y ->
         y.a=x.a and y.b=y.a and y.t<=1 and y.d*y.r<=y.a and (y.t<>0 or y.h=y.r))
      then ScreenFail("(4) certified orbit"); fi;
    fi;
  od;
end;;

L4Run := function()
  local cases,j,step;
  cases := [];
  for j in [90,92,31,41,46,50,53,69,135,173,178,181,183,184,186,209,211,213,
            215,224,232,234,351,361,362,363,377,387,414,467] do
    Add(cases,L4Case(SmallGroup(729,j),3,Concatenation("729.",String(j))));
  od;
  step := L4Case(cases[2].A,3,"Aut(729.92)");
  Add(cases,step);
  Add(cases,L4Case(SmallGroup(2187,7581),3,"2187.7581"));
  Add(cases,L4Case(SmallGroup(3125,38),5,"3125.38"));
  L4Orbits(cases);
  Print("Nontrivial cases checked: ",Length(cases),"\n");
  # The revised hypotheses require P nontrivial; 1 is intentionally excluded.
  Print("Trivial group omitted by revised nontriviality hypothesis.\n");
end;;
L4Run();
ScreenPass();

