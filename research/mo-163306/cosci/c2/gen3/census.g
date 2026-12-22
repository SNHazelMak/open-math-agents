SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Tradeoff census: Case-2 faithful pairs of order 32 and 64.
# Record whether equal class(M),class(N) can coexist with equal |G_v^2|.
nvis:=0;; nhit:=0;; nfaith:=0;; neqboth:=0;; nsplit:=0;;
for n in [32,64] do
 for id in [1..NrSmallGroups(n)] do
  P:=SmallGroup(n,id); nvis:=nvis+1;
  if not IsPGroup(P) or PrimePGroup(P)<>2 then continue; fi;
  phi:=FrattiniSubgroup(P);
  V:=P/phi; if RankPGroup(V)<3 then continue; fi;
  # normal N containing phi with P/N = C2^2: kernels of epis V -> C2^2
  gens:=MinimalGeneratingSet(V);
  # enumerate codim-2 subspaces via pairs of independent linear forms is heavier;
  # use normal subgroups between phi and P of index 4 with quotient C2^2.
  norms:=Filtered(NormalSubgroups(P),H->Size(H)=n/4 and AbelianInvariants(P/H)=[2,2] and IsSubset(H,phi));
  for N in norms do
   Ms:=Filtered(NormalSubgroups(P),H->Size(H)=n/4 and AbelianInvariants(P/H)=[4] and Size(ClosureGroup(H,N))=n);
   if Ms=[] then continue; fi;
   G:=Filtered(MaximalSubgroups(P),H->IsSubset(H,N));
   if Length(G)<>3 then continue; fi;
   if IsSubset(DerivedSubgroup(N),CommutatorSubgroup(N,P)) then continue; fi; # trivial action
   nfaith:=nfaith+1;
   ago:=List(G,X->Size(Agemo(X,2,1)));
   cls:=Set(List(Concatenation(Ms,[N]),NilpotencyClassOfGroup));
   if Length(Set(ago))=1 and Length(cls)=1 then
    neqboth:=neqboth+1;
    Print("BOTH ",n," ",id," ago ",ago," class ",cls[1]," |M'| ",List(Ms,X->Size(DerivedSubgroup(X)))," |N'| ",Size(DerivedSubgroup(N)),"\n");
   else
    nsplit:=nsplit+1;
   fi;
   nhit:=nhit+1;
  od;
 od;
od;
Print("visited ",nvis," faithful-case2-markings ",nfaith," split ",nsplit," equal-class-and-squares ",neqboth,"\n");
QUIT;
