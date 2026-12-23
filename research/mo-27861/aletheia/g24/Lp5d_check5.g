Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g24/Lp5d_lib.g");
# consistency: general Fox-calculus H^1 equals the elementary-quotient H^1 for N = Phi(P)
for id in [[3125,38],[729,31],[729,41],[729,90],[729,135],[729,173],[729,414],[729,467]] do
 P:=SmallGroup(id[1],id[2]); p:=Factors(id[1])[1]; F:=FrattiniSubgroup(P); K:=Omega(Centre(F),p,1);
 B:=Lp5dFrattBasis(P,F,[]);
 h1:=Lp5dH1(List(B,x->Lp5dMat(K,x,p)),p); h2:=Lp5dH1Gen(P,F,K,p);
 Print("CONSIST ",id," ",h1," ",h2,"\n");
 if h1<>h2 then ScreenFail("H1 mismatch"); fi;
od;
# general (b') on the residual group 729#90
P:=SmallGroup(729,90); ME:=Lp5dMaxEA(P,3);
for M in ME[2] do
 Print("GENB 729#90 M=",AbelianInvariants(M)," M normal=",IsNormal(P,M)," viol=",Lp5dGeneralB(P,3,M,1),"\n");
od;
P:=SmallGroup(729,90);
Print("729#90 info: class ",NilpotencyClassOfGroup(P)," Z ",AbelianInvariants(Centre(P))," Phi ",IdGroup(FrattiniSubgroup(P))," K ",AbelianInvariants(Omega(Centre(FrattiniSubgroup(P)),3,1))," exp ",Exponent(P)," normals ",Length(NormalSubgroups(P)),"\n");
ScreenPass();
