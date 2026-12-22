# T2 verifier: direct-factor central count c >= d+r-2 for G = J x C (Section 4).
SizeScreen([200,40]);;
Lg:=n->LogInt(n,2);;
cnt:=0;; tight:=0;;
for n in [8,16,32] do
  for i in [1..NrSmallGroups(n)] do
    J:=SmallGroup(n,i);
    if IsAbelian(J) then continue; fi;
    for k in [1,2,3] do
      if n*2^k>128 then continue; fi;
      G:=DirectProduct(J,CyclicGroup(2^k)); G:=Image(IsomorphismPcGroup(G));
      A:=AutomorphismGroup(G); iso:=IsomorphismPermGroup(A); Ap:=Image(iso);
      I:=Image(iso,InnerAutomorphismsAutomorphismGroup(A));
      T:=Centralizer(Ap,I);   # central automorphisms = centralizer of Inn
      c:=Lg(Index(T,Intersection(T,I)));
      d:=Length(MinimalGeneratingSet(G)); r:=Length(AbelianInvariants(Centre(G)));
      if c<d+r-2 then Print("FAIL ",[n,i,k,c,d,r],"\n"); Error(); fi;
      cnt:=cnt+1; if c=d+r-2 then tight:=tight+1; fi;
    od;
  od;
od;
Print("direct-factor tests ",cnt," tight ",tight,"\nT2 VER1 DIRECT DONE\n");
QUIT;
