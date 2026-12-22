# Independent checks of O1_rev.md. Run in the g10 directory with GAP -q -b -T.
SizeScreen([160,24]);;
Print("GAP ", GAPInfo.Version, "\n");
counts := rec(total:=0, eqF:=0, eqR:=0, fixed:=0, primes:=0, solOut:=0, mismatch:=0);;
CheckOne := function(label, G)
  local A, iso, B, c, I, F, R, U, V, f, r, O, outmap, p, x, y, z, d, alpha, i,
        Q, nat, gens, qgens, induced, inn, S, T, fixed, ok, soluble;
  ok := function(test, msg)
    if not test then Error("FAIL at ", label, ": ", msg); fi;
  end;
  A := AutomorphismGroup(G);
  iso := IsomorphismPermGroup(A);
  B := Image(iso);
  c := function(H)
    return Subgroup(B,List(GeneratorsOfGroup(H),g->Image(iso,InnerAutomorphism(G,g))));
  end;
  I := c(G);
  ok(IsNormal(B,I) and Size(I)*Size(Centre(G))=Size(G),"inner map");
  F := FittingSubgroup(G); R := RadicalGroup(G);
  U := FittingSubgroup(B); V := RadicalGroup(B);
  ok(c(F)=Intersection(I,U) and c(R)=Intersection(I,V),"radical and Fitting images");
  f := Index(G,F)=Index(B,U);
  r := Index(G,R)=Index(B,V);
  ok(Index(B,U) mod Index(G,F)=0 and f=(ClosureGroup(I,U)=B),"F criterion");
  ok(Index(B,V) mod Index(G,R)=0 and r=(ClosureGroup(I,V)=B),"R criterion");
  outmap := NaturalHomomorphismByNormalSubgroup(B,I);
  O := Image(outmap);
  soluble := IsSolvableGroup(O);
  ok(not f or (r and IsNilpotentGroup(O)),"F equality");
  ok(not r or soluble,"R equality");
  S := Last(DerivedSeriesOfGroup(G));
  T := Last(DerivedSeriesOfGroup(B));
  ok(IsSubgroup(T,c(S)) and Size(S)=Size(c(S))*Size(Intersection(S,Centre(G))),"perfect core");
  ok(soluble=(T=c(S)),"Out solvability iff perfect core image equality");
  for p in Set(Concatenation(PrimeDivisors(Size(G)),PrimeDivisors(Size(B)))) do
    x := PCore(G,p); y := PCore(B,p); z := PCore(I,p);
    ok(c(x)=z and z=Intersection(I,y),"p-core images");
    d := Size(SylowSubgroup(O,p));
    ok(Size(Image(outmap,y))=Index(y,z),"p-core projection");
    if Index(y,z)<>d then
      counts.mismatch := counts.mismatch+1;
      ok(not f,"Sylow order");
    fi;
    if f then
      ok(Image(outmap,y)=SylowSubgroup(O,p),"Sylow equality");
      ok(Size(y)*Size(SylowSubgroup(Centre(G),p))=Size(x)*d,"p-core formula");
      counts.primes := counts.primes+1;
    fi;
  od;
  if r then
    counts.eqR := counts.eqR+1;
    nat := NaturalHomomorphismByNormalSubgroup(G,R);
    Q := Image(nat);
    ok(Size(Q)=Index(B,V) and IsTrivial(Centre(Q)),"radical quotient size");
    gens := GeneratorsOfGroup(G);
    qgens := List(gens,g->Image(nat,g));
    induced := a->List(gens,g->Image(nat,Image(a,g)));
    for i in GeneratorsOfGroup(V) do
      ok(induced(PreImagesRepresentative(iso,i))=qgens,"kernel contains R(Aut)");
    od;
    if Size(Q)>1 then
      inn := Set(AsList(Q),q->List(qgens,t->t^q));
      ok(Length(inn)=Index(B,V),"kernel order");
      for alpha in GeneratorsOfGroup(A) do
        ok(induced(alpha) in inn,"outer action on Q");
      od;
    fi;
  fi;
  fixed := Size(B)=Size(G) and IsomorphismGroups(G,B)<>fail;
  if fixed then
    counts.fixed := counts.fixed+1;
    ok(f and r and Size(S)=Size(T) and Size(S)=Size(c(S)),"fixed-point consequences");
    ok(not IsTrivial(R) or IsTrivial(O),"complete radical-free fixed point");
  fi;
  if f then counts.eqF := counts.eqF+1; fi;
  if soluble then counts.solOut := counts.solOut+1; fi;
  counts.total := counts.total+1;
  if IsString(label) then
    Print(label," [size, |Aut|, |Out|, F=, R=, fixed] ",[Size(G),Size(B),Size(O),f,r,fixed],"\n");
  fi;
end;;
for n in [1..96] do
  for k in [1..NrSmallGroups(n)] do
    CheckOne([n,k],SmallGroup(n,k));
  od;
  if n mod 16=0 then Print("through ",n,": ",counts.total,"\n"); fi;
od;
Print("Exhaustive: ",counts,"\n");
for G in [SymmetricGroup(5),SL(2,5),DirectProduct(AlternatingGroup(5),CyclicGroup(IsPermGroup,2)),
          DirectProduct(SymmetricGroup(5),CyclicGroup(IsPermGroup,2)),
          DirectProduct(AlternatingGroup(5),AlternatingGroup(5)),
          DirectProduct(SymmetricGroup(5),SymmetricGroup(5))] do
  CheckOne(StructureDescription(G),G);
od;
Print("With controls: ",counts,"\n");
Print("DONE\n");
QUIT;
