SizeScreen([4000,24]);;
LoadPackage("nq");;
f:=FreeGroup("t","a","b","z");;
t:=f.1;; a:=f.2;; b:=f.3;; z:=f.4;;
# Force abelianization C4 x C2 x C2 and try to keep [[t,a],t] of order 4.
rels:=[t^4, a^2, b^2, z^4,
 Comm(z,t), Comm(z,a), Comm(z,b),
 Comm(a,b),
 Comm(Comm(t,a),t)/z,
 Comm(Comm(t,a),a), Comm(Comm(t,b),t), Comm(Comm(t,b),b), Comm(Comm(a,b),t)];;
g:=f/rels;;
q:=NilpotentQuotient(g,3);;
Print("|Q|=",Size(q)," class ",NilpotencyClassOfGroup(q)," ab ",AbelianInvariants(q),"\n");
Print("exp gamma3 ",Exponent(LowerCentralSeries(q)[3])," exp' ",Exponent(DerivedSubgroup(q)),"\n");
Print("P4 in Z ",IsSubset(Centre(q),Agemo(q,2,2)),"\n");
QUIT;
