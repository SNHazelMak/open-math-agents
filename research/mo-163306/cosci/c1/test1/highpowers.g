SizeScreen([4000,24]);;
Read("evolve/cands/g3_A3.g");;
OnlyPowers:=true;;
Read("cosci/c1/test1/powers.g");;
High4:=function()
 local P,s,M,T,N,X,G,a,b,c;
 P:=Candidate(); X:=DerivedSubgroup(P);
 Assert(0,NilpotencyClassOfGroup(P)=2 and Exponent(X)=16);
 M:=EvKernelsToC4(P)[1]; N:=FrattiniSubgroup(P);
 s:=[0,0,0,0,0];
 H4Collect(P,M,N,s);
 Print("prior g3_A3, class two, exp X=16; formula checks ",s,". MN is not P, no witness inference.\n");
end;;
High4();QUIT;
