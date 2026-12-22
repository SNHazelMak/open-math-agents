SizeScreen([200,100]);;
Print("GAP ",GAPInfo.Version,"\n");

V2Base := function()
  local n,i,K,D,Q,A,c120,c143,good,nonab,U;
  c120:=0; c143:=0; good:=[]; nonab:=[];
  for n in [2..143] do
    if IsPrimePowerInt(n) then continue; fi;
    for i in [1..NrSmallGroups(n)] do
      K:=SmallGroup(n,i);
      if not IsTrivial(Centre(K)) then continue; fi;
      c143:=c143+1;
      if n<=120 then c120:=c120+1; fi;
      D:=K;
      for U in NormalSubgroups(K) do
        if IsNilpotentGroup(K/U) then D:=Intersection(D,U); fi;
      od;
      Q:=K/D;
      if n<=120 or not IsAbelian(Q) then
        A:=AutomorphismGroup(K);
        if not IsAbelian(Q) then
          Add(nonab,[[n,i],IdGroup(Q),Size(A)/n]);
        elif n<=120 and Size(A)=n then
          Add(good,[n,i,StructureDescription(K)]);
        fi;
      fi;
    od;
  od;
  Print("centreless through 120,143: ",[c120,c143],"\ncomplete/abelian Q: ",good,"\nnonabelian Q: ",nonab,"\n");
  if [c120,c143,Length(good)]<>[90,104,8] or nonab<>[[[72,40],[8,3],2],[[72,41],[8,4],6]] then Error("census"); fi;
end;;

# T acts on the disjoint union of Q (by right multiplication) and P (by automorphisms).
V2Local := function(P,N,aut,p)
  local h,Q,qelts,pelts,gens,shift,aPerm,dPerm,R,T,A,S,C,d,r,IN,M,x,cs,ms,rs,idx,ab,sz,cn,sc,as,check,si;
  h:=NaturalHomomorphismByNormalSubgroup(P,N);
  Q:=Image(h); qelts:=AsList(Q); pelts:=AsList(P); gens:=GeneratorsOfGroup(P);
  shift:=Size(Q);
  aPerm:=a->PermList(Concatenation([1..shift], List(pelts,x->shift+Position(pelts,Image(a,x)))));
  dPerm:=g->PermList(List(qelts,q->Position(qelts,q*Image(h,g)))) * aPerm(ConjugatorAutomorphism(P,g));
  C:=Intersection(N,Centre(P));
  d:=Length(AbelianInvariants(Q)); r:=Length(AbelianInvariants(C));
  R:=Filtered(aut,a->ForAll(gens,x->x^-1*Image(a,x) in N));
  S:=Filtered(R,a->ForAll(gens,x->x^-1*Image(a,x) in C) and ForAll(GeneratorsOfGroup(N),x->Image(a,x)=x));
  sz:=Product(AbelianInvariants(Q),i->Product(AbelianInvariants(C),j->Gcd(i,j)));
  R:=Group(List(R,aPerm),());
  S:=Group(List(S,aPerm),());
  IN:=Group(List(GeneratorsOfGroup(N),dPerm),());
  M:=Filtered(AsList(Centre(N)),x->ForAll(gens,g->Comm(g,x) in C));
  si:=ClosureGroup(S,IN);
  T:=ClosureGroup(R,Group(List(gens,dPerm),()));
  if Size(T)<>Size(Q)*Size(R) or Size(S)<>sz or Size(si)<>sz*Size(N)/Length(M) or
     not IsNormal(T,S) or not IsAbelian(S) or
     not ForAll(gens,g->ForAll(GeneratorsOfGroup(S),a->Comm(a,dPerm(g))=())) then Error("local"); fi;
  if not IsPGroup(T) or (Size(T)>1 and PrimePGroup(T)<>p) then return [0,0,0,0,0]; fi;
  A:=Subgroup(S,Filtered(AsList(S),a->a^p=()));
  cs:=Intersection(R,Centre(T)); rs:=Length(AbelianInvariants(cs));
  ms:=Subgroup(R,Filtered(AsList(Centre(R)),a->ForAll(GeneratorsOfGroup(T),g->Comm(g,a) in cs)));
  idx:=Index(R,ms); ab:=IsAbelian(R);
  as:=Index(A,Intersection(A,ms));
  if Size(A)<>p^(d*r) or Intersection(A,ms)<>Intersection(A,cs) or
     Intersection(A,Centre(R))<>Intersection(A,cs) or
     Maximum(p,idx)<p*as or as*p^rs<p^(d*r) or
     (ab and as<>1) or (not ab and idx<p*as) or
     (R=S and cs<>R) then Error("two-step"); fi;
  cn:=0; sc:=0; check:=0;
  if ab then cn:=1; fi;
  if as>1 then sc:=1; fi;
  if not IsAbelian(Q) and r>=d and not IsSubset(Centre(P),N) and cs<>R and Size(T)<=32 then check:=1; fi;
  return [1,cn,1-cn,sc,check];
end;;

V2Run := function()
  local n,i,P,N,aut,cnt,stats,p,ids;
  for n in [4,8,9,16,27,32,81,64] do
    p:=SmallestPrimeDivisor(n); cnt:=0; stats:=[0,0,0,0,0];
    ids:=[1..NrSmallGroups(n)];
    if n=64 then ids:=[60,62,202,205]; fi;
    for i in ids do
      P:=SmallGroup(n,i); aut:=fail;
      for N in NormalSubgroups(P) do
        if n>16 and IsAbelian(P/N) then continue; fi;
        if n=64 and IdGroup(P/N)<>[8,3] then continue; fi;
        if aut=fail then aut:=AsList(AutomorphismGroup(P)); fi;
        cnt:=cnt+1; stats:=stats+V2Local(P,N,aut,p);
      od;
    od;
    Print("P=",n," covers=",cnt," [p-successor, abelian kernel, nonabelian kernel, nontrivial A-index, possible small nondirect edge]=",stats,"\n");
  od;
end;;
V2Base();
V2Run();
Print("V2 PASS\n");
QUIT;
