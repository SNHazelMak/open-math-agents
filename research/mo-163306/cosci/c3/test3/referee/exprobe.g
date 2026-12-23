SizeScreen([4000,24]);;
# Probe whether class 3 and abelianization C4 x C2 force exp(gamma3)|2.
# A positive-order-4 central value would refute the global corollary's exponent step.
f:=FreeGroup("t","a","z");;
t:=f.1;; a:=f.2;; z:=f.3;;
rels:=[t^8, a^2, z^4, Comm(z,t), Comm(z,a), Comm(Comm(t,a),t)/z, Comm(Comm(t,a),a)];;
g:=f/rels;;
if LoadPackage("nq")<>true then
 Print("nq unavailable\n");
else
 q:=NilpotentQuotient(g,3);;
 Print("nq |Q|=",Size(q)," class ",NilpotencyClassOfGroup(q)," ab ",AbelianInvariants(q),"\n");
 Print("exp gamma3 ",Exponent(LowerCentralSeries(q)[3])," exp derived ",Exponent(DerivedSubgroup(q)),"\n");
fi;
QUIT;
