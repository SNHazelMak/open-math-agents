SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
OnlyFunctions:=true;;
Read("evolve/evaluate.g");;
Read("evolve/cands/g11_B1.g");;
RefNorm:=function(G,L)
  local q,t,I;
  t:=First(GeneratorsOfGroup(G),x->not x^2 in L);
  q:=NaturalHomomorphismByNormalSubgroup(L,DerivedSubgroup(L));
  I:=Subgroup(Image(q),Concatenation([Image(q,t^4)],
    List(GeneratorsOfGroup(L),x->Image(q,Product([0..3],i->x^(t^i))))));
  return [AbelianInvariants(L),AbelianInvariants(I),AbelianInvariants(Image(q)/I)];
end;;
CheckExact:=function()
  local P,M,N,H,G,A,mx,L,known,tau,inv,ms,pre,pair,B;
  P:=Candidate();
  ms:=EvKernelsToC4(P);
  for N in EvTriples(P)[2] do
    G:=N[2]; N:=N[1];
    if Size(DerivedSubgroup(N))<>4 then continue; fi;
    for M in ms do
      if Size(Intersection(M,N))<>256 or EvInv(M)<>EvInv(N) or not EvIso(M,N) then continue; fi;
      G:=Filtered(MaximalSubgroups(P),g->IsSubset(g,N));
      H:=List(G,g->Intersection(g,M));
      Print("Exact markings ",Size(P)," Gab ",List(G,AbelianInvariants)," Hab ",List(H,AbelianInvariants),
        " transfer PM ",RefNorm(P,M),"\n");
      Print("P gens ",GeneratorsOfGroup(P)," M ",GeneratorsOfGroup(M)," N ",GeneratorsOfGroup(N),"\n");
      mx:=MaximalSubgroups(N);
      pre:=List(mx,EvInv);
      for A in G do
        known:=[];
        Print("G ",GeneratorsOfGroup(A),"\n");
        for L in EvKernelsToC4(A) do
          if IsSubset(N,L) then continue; fi;
          tau:=RefNorm(A,L);
          inv:=EvInv(L);
          for B in mx{Positions(pre,inv)} do
            if not EvIso(B,L) then continue; fi;
            for pair in known do
              if pair[1]=tau and pair[2]<>inv then
                Print("K1prime FALSE: N is A; tau=",tau,"\nL1 ",GeneratorsOfGroup(pair[3])," L2 ",GeneratorsOfGroup(L),
                  "\nB1 ",GeneratorsOfGroup(pair[4])," B2 ",GeneratorsOfGroup(B),"\nInv1 ",pair[2],"\nInv2 ",inv,"\n");
                return;
              fi;
            od;
            Add(known,[tau,inv,L,B]);
            break;
          od;
        od;
        Print("Actual eligible types by invariants ",Length(Set(known,p->p[2])),"\n");
      od;
      return;
    od;
  od;
end;;
CheckExact();;
QUIT;
