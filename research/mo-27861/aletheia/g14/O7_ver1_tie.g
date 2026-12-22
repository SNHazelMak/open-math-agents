# Verifier check: the two tie pairs. Build all pushouts with exact centre, and compute |Aut| for
# representatives of the distinct (Exponent, |gamma3|, AbelianInvariants, |Aut|) classes. Expect every |Aut| > 256.
SizeScreen([256,100]);;
O7Tie := function(n,i,z)
  local I,Z,ep,S,M,gs,vals,D,f,g,ims,N,E,reps,inv,cnt,P,a;
  I := SmallGroup(n,i); Z := AbelianGroup(z);
  ep := SchuMu(I,2); S := Source(ep); M := Kernel(ep);
  gs := IndependentGeneratorsOfAbelianGroup(M);
  vals := Cartesian(List(gs,v->Filtered(Elements(Z),y->y^Order(v)=One(Z))));
  D := DirectProduct(S,Z); f := Embedding(D,1); g := Embedding(D,2);
  reps := []; cnt := 0;
  for ims in vals do
    N := Subgroup(D,List([1..Length(gs)],j->Image(f,gs[j])*Image(g,ims[j])^-1));
    E := D/N;
    if Size(Centre(E))<>Size(Z) then continue; fi;
    cnt := cnt+1;
    P := Image(IsomorphismPcGroup(E));
    if IdGroup(P/Centre(P))<>[n,i] then Error("quotient"); fi;
    inv := [Exponent(P),Size(LowerCentralSeries(P)[3]),AbelianInvariants(P),AbelianInvariants(Centre(P)),
            Collected(List(ConjugacyClasses(P),c->[Order(Representative(c)),Size(c)]))];
    if ForAny(reps,r->r[1]=inv) then continue; fi;
    a := Size(AutomorphismGroup(P));
    Add(reps,[inv,a]);
    Print("  ",[n,i]," ",z," class rep: exp=",inv[1]," |g3|=",inv[2]," ab=",inv[3]," |Aut|=",a,"\n");
  od;
  Print([n,i]," ",z," exact-centre maps=",cnt," classes=",Length(reps)," min|Aut|=",Minimum(List(reps,r->r[2])),"\n");
end;;
O7Tie(32,2,[2,8]);
O7Tie(128,2,[2,2]);
Print("DONE\n");
QUIT;
