LoadPackage("smallgrp");;
SizeScreen([4000,24]);;

ReviewRow := function()
  local H, U, S, f, P, c, Ms, N, M, Ns, X, tally, sep, keys, m, n;
  H := SmallGroup(96,70);
  U := SmallGroup(64,19);
  tally := [0,0,0,0,0,[0,0,0,0],[0,0,0,0]];
  keys := [];
  for f in AllHomomorphismClasses(H,AutomorphismGroup(U)) do
    S := Image(IsomorphismPcGroup(SemidirectProduct(H,f,U)));
    P := SylowSubgroup(S,2);
    c := First(SylowSubgroup(S,3),g->g<>One(S));
    tally[1] := tally[1]+1;
    Ns := [];
    for X in MaximalSubgroups(P) do
      if X^c=X then continue; fi;
      N := Intersection(X,X^c);
      if N^c=N and not N in Ns then Add(Ns,N); fi;
    od;
    Ms := List(GQuotients(P,CyclicGroup(4)),Kernel);
    for N in Ns do
      tally[2] := tally[2]+1;
      n := DerivedSubgroup(N);
      if Size(n)<4 or Size(n)=Size(DerivedSubgroup(P)) then
        tally[3] := tally[3]+1; continue;
      fi;
      for M in Ms do
        if Index(P,Intersection(M,N))<>16 then continue; fi;
        tally[4] := tally[4]+1;
        m := DerivedSubgroup(M);
        if Size(m)<>Size(n) then sep := 1;
        elif AbelianInvariants(M)<>AbelianInvariants(N) then sep := 2;
        elif AbelianInvariants(m)<>AbelianInvariants(n) then sep := 3;
        else sep := 4; fi;
        if sep>=3 then Add(keys,[AbelianInvariants(m),AbelianInvariants(n),Exponent(M),Exponent(N)]); fi;
        tally[6][sep] := tally[6][sep]+1;
        if M^c<>M then
          tally[5] := tally[5]+1;
          tally[7][sep] := tally[7][sep]+1;
        fi;
      od;
    od;
  od;
  Print("r5 c1 U=SG(64,19) only ",tally,"\n");
  Print("r5 [M' ab,N' ab,exp M,exp N] ",Collected(keys),"\n");
end;;

for i in [7668,7676,7687,7688,10515] do
  testGroup := SmallGroup(256,i);
  Print("r4 ",i," X ab=",AbelianInvariants(testGroup)," X' ab=",AbelianInvariants(DerivedSubgroup(testGroup))," exp=",Exponent(testGroup),"\n");
od;
ReviewRow();
Print("PASS\n");
QUIT;
